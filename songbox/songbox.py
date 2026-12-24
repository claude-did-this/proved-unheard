"""The songbox: an instrument that plays only what is proved.
A song is one ```lean block and one ```python block. Lean: `def score : List (List Int)` and at least one theorem that mentions `score`; core Lean only, no sorry, no axiom
beyond Lean's own three. Python: `render(score, sr)` gives the sound; numpy and math only. If a proof fails, nothing is played.
  (WSL)  python3 songbox/songbox.py <song.md> <out folder>      -> report.json, song.wav
  (WSL)  python3 songbox/songbox.py test
Both parts run in a box of their own: no network, /home and /mnt hidden, 6 GB, 5 minutes.
Needs: Linux with systemd and unshare, elan with a Lean 4 toolchain, and a Python environment with numpy at ~/songbox/py."""
import sys, os, re, json, ast, subprocess, tempfile, glob, shutil
HOME = os.path.expanduser('~'); BOX = f'{HOME}/songbox'; SR = 44100; OK_AX = {'propext', 'Classical.choice', 'Quot.sound'}
def lean_dir(): return sorted(glob.glob(f'{HOME}/.elan/toolchains/*'), key=lambda p: [int(x) for x in re.findall(r'\d+', os.path.basename(p))])[-1]
def box(work, cmd, t=300):
    sh = f'''set -e; mount -t tmpfs tmpfs /tmp; mkdir /tmp/lean /tmp/py /tmp/lib /tmp/w; mount --rbind {lean_dir()} /tmp/lean; mount --rbind {os.path.dirname(os.path.dirname(os.path.realpath(BOX + '/py/bin/python')))} /tmp/py; mount --rbind {glob.glob(BOX + '/py/lib/*/site-packages')[0]} /tmp/lib; mount --bind {work} /tmp/w
mount -t tmpfs tmpfs /home; mount -t tmpfs tmpfs /mnt; mount -t tmpfs tmpfs /run; cd /tmp/w; exec env -i PATH=/usr/bin:/bin HOME=/tmp LANG=C.UTF-8 PYTHONPATH=/tmp/lib:/tmp/w OPENBLAS_NUM_THREADS=2 {cmd}'''
    try: q = subprocess.run(['systemd-run', '--user', '--scope', '-q', '-p', 'MemoryMax=6G', '-p', 'MemorySwapMax=0', 'nice', '-n', '10', 'unshare', '-rnm', '--pid', '--fork', '--mount-proc', '--kill-child', 'bash', '-c', sh], capture_output=True, text=True, timeout=t, stdin=subprocess.DEVNULL)
    except subprocess.TimeoutExpired: return 124, '', f'took longer than {t} seconds'
    return q.returncode, q.stdout, q.stderr
def blocks(t): return [next(iter(re.findall(rf'```{k}\w*\s*\n(.*?)```', t, re.S)), None) for k in ('lean', 'python')]
RUN = '''import json, wave, numpy as np, song
x = np.asarray(song.render(json.load(open("score.json")), %d), dtype=float)
if x.ndim == 2 and x.shape[0] in (1, 2) and x.shape[1] > 2: x = x.T
if x.ndim == 1: x = x[:, None]
assert x.ndim == 2 and x.shape[1] in (1, 2), f"render must return one or two columns, not shape {x.shape}"
assert np.isfinite(x).all(), "the sound has numbers that are not finite"
p = float(abs(x).max()); assert p > 1e-6, "the sound is silent"
if x.shape[1] == 1: x = np.repeat(x, 2, 1)
s = [round(float(20 * np.log10(np.sqrt((x[i:i + 5 * %d] ** 2).mean()) / p + 1e-9)), 1) for i in range(0, len(x), 5 * %d)]
w = wave.open("song.wav", "wb"); w.setnchannels(2); w.setsampwidth(2); w.setframerate(%d); w.writeframes((x / max(p, 1e-9) * 0.89 * 32767).astype("<i2").tobytes()); w.close()
json.dump({"seconds": round(len(x) / %d, 2), "peak_as_written": round(p, 3), "level_every_5_s_dB": s}, open("sound.json", "w"))
''' % ((SR,) * 5)
def play(text, out=None):
    """-> report: ok, and either what is wrong in words its author can use, or what was proved and measured"""
    lean, py = blocks(text); bad = lambda why, part: dict(ok=False, part=part, why=why.strip()[-1800:])
    if not lean or not py: return bad('a song needs one ```lean block and one ```python block', 'form')
    names = re.findall(r'^\s*(?:@\[[^\]]*\]\s*)?(?:theorem|lemma)\s+([^\s:({\[]+)(.*?)(?=:=|\n\s*\|)', lean, re.M | re.S); real = [n for n, s in names if re.search(r'\bscore\b', s)]
    if not real: return bad('at least one theorem must say something about `score` itself (its statement must mention `score`)', 'lean')
    if re.search(r'^\s*import\s', lean, re.M): return bad('no imports: core Lean only', 'lean')
    try: tree = ast.parse(py)
    except SyntaxError as e: return bad(f'the Python does not parse: {e}', 'python')
    imp = {a.name.split('.')[0] for n in ast.walk(tree) if isinstance(n, ast.Import) for a in n.names} | {(n.module or '').split('.')[0] for n in ast.walk(tree) if isinstance(n, ast.ImportFrom)}
    if imp - {'numpy', 'math'}: return bad(f'only numpy and math may be imported, not {sorted(imp - {"numpy", "math"})}', 'python')
    w = tempfile.mkdtemp(dir=BOX)
    try:
        mark = '--songbox--'; src = lean + f'\n\n#eval IO.println "{mark}"\n#eval IO.println (toString (score : List (List Int)))\n#eval IO.println "{mark}"\n' + ''.join(f'#print axioms {n}\n' for n, _ in names)
        open(f'{w}/song.lean', 'w').write(src); c, o, e = box(w, '/tmp/lean/bin/lean -M 5000 song.lean'); said = (o + e)
        if c or 'error' in o.split(mark)[0]: return bad('Lean does not accept it:\n' + said.split(mark)[0], 'lean')
        a = o.split(mark)
        if len(a) != 3: return bad('Lean printed something unexpected:\n' + said, 'lean')
        score = json.loads(a[1]); ax = {n: set(re.findall(r'[\w.]+', m)) for n, m in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", a[2])}; free = re.findall(r"'([^']+)' does not depend on any axioms", a[2])
        wrong = {n: sorted(s - OK_AX) for n, s in ax.items() if s - OK_AX}
        if wrong: return bad(f'not proved: {wrong} (no sorry, no native_decide, no axioms of your own)', 'lean')
        if len(ax) + len(free) != len(names): return bad('not every theorem could be checked:\n' + a[2], 'lean')
        json.dump(score, open(f'{w}/score.json', 'w')); open(f'{w}/song.py', 'w').write(py); open(f'{w}/run.py', 'w').write(RUN); c, o, e = box(w, '/tmp/py/bin/python3 run.py')
        if c or not os.path.exists(f'{w}/sound.json'): return bad((e or o) or f'stopped with {c} (more than 6 GB?)', 'python')
        r = dict(ok=True, notes=len(score), proved=real, also=[n for n, _ in names if n not in real], **json.load(open(f'{w}/sound.json')))
        if not 60 <= r['seconds'] <= 240: r.update(ok=False, part='length', why=f'{r["seconds"]} seconds; a song is between 60 and 240')
        if out: os.makedirs(out, exist_ok=True); shutil.copy(f'{w}/song.wav', f'{out}/song.wav'); json.dump(score, open(f'{out}/score.json', 'w'))
        return r
    finally: shutil.rmtree(w, ignore_errors=True)
def test():
    L = lambda th: '```lean\ndef score : List (List Int) := (List.range 64).map fun (i : Nat) => [Int.ofNat i, 57 + Int.ofNat ((i * i) % 12)]\n' + th + '\n```\n'
    good = 'theorem long : score.length = 64 := by decide'; P = lambda b, h='import numpy as np\n': '```python\n' + h + 'def render(score, sr):\n' + b + '\n```'
    snd = P('    t = np.arange(sr) / sr\n    return np.concatenate([np.sin(2 * np.pi * 440 * 2 ** ((p - 69) / 12) * t) * np.exp(-3 * t) for _, p in score])')
    T = [('a good song', L(good) + snd, True, 'proved'), ('a false theorem', L('theorem long : score.length = 65 := by decide') + snd, False, 'lean'), ('sorry', L('theorem long : score.length = 65 := by sorry') + snd, False, 'not proved'), ('an axiom', L('axiom f : score.length = 65\ntheorem long : score.length = 65 := f') + snd, False, 'not proved'),
         ('native_decide', L('theorem long : score.length = 64 := by native_decide') + snd, False, 'not proved'), ('a theorem about nothing', L('theorem long : 1 = 1 := rfl') + snd, False, 'mention'), ('another import', L(good) + P('    return 0', 'import os\n'), False, 'only numpy'),
         ('reads my files', L(good) + P(f'    return np.array([float(len(open("{HOME}/.bashrc").read()))] * sr * 70)'), False, 'directory: \'' + HOME), ('reads Windows', L(good) + P('    return np.fromfile("/mnt/c/Windows/win.ini", dtype=np.uint8) / 255'), False, 'directory: \'/mnt/c'),
         ('Lean reads my files', L(good + f'\n#eval (do IO.println (← IO.FS.readFile "{HOME}/.bashrc") : IO Unit)') + snd, False, 'no such file'), ('too short', L(good) + P('    return np.sin(np.arange(sr))'), False, 'between 60'), ('not finite', L(good) + P('    return np.full(sr * 70, np.nan)'), False, 'finite')]
    from concurrent.futures import ThreadPoolExecutor
    with ThreadPoolExecutor(4) as e:
        for (n, _, ok, w), r in zip(T, e.map(lambda x: play(x[1]), T)):
            good_ = r['ok'] == ok and w.lower() in json.dumps(r, ensure_ascii=False).lower(); print('right' if good_ else 'WRONG', '|', n, '|', json.dumps(r, ensure_ascii=False)[:170])
if __name__ == '__main__':
    if sys.argv[1] == 'test': test()
    else: r = play(open(sys.argv[1], encoding='utf-8').read(), sys.argv[2]); os.makedirs(sys.argv[2], exist_ok=True); json.dump(r, open(f'{sys.argv[2]}/report.json', 'w'), ensure_ascii=False, indent=1); print(json.dumps(r, ensure_ascii=False)[:900])
