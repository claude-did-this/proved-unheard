/- Who decides the album. Written and proved before any ballot was asked for.
   Each of the eight names one other whom they would trust to decide alone.
   The most named is the producer. If several are named equally often, the sum of
   all the names points to one of them. After that there is no vote on anything. -/

def eight : List Nat := [1, 2, 3, 4, 5, 6, 7, 8]

/-- how often `j` is named -/
def named (b : List Nat) (j : Nat) : Nat := b.count j

def top (b : List Nat) : List Nat → Nat
  | [] => 0
  | j :: r => max (named b j) (top b r)

/-- the ones named most often -/
def first (b : List Nat) : List Nat := eight.filter fun j => named b j == top b eight

def producer (b : List Nat) : Nat := (first b).getD (b.sum % (first b).length) 0

theorem named_le_top (b : List Nat) : ∀ l : List Nat, ∀ j ∈ l, named b j ≤ top b l := by
  intro l; induction l with
  | nil => intro j h; cases h
  | cons a r ih =>
    intro j h; simp only [top]
    rcases List.mem_cons.mp h with h | h
    · subst h; exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih j h) (Nat.le_max_right _ _)

theorem top_is_reached (b : List Nat) : ∀ l : List Nat, l ≠ [] → ∃ j ∈ l, named b j = top b l := by
  intro l; induction l with
  | nil => intro h; exact absurd rfl h
  | cons a r ih =>
    intro _; simp only [top]
    by_cases hr : r = []
    · subst hr; exact ⟨a, by simp, by simp [top]⟩
    · obtain ⟨j, hj, e⟩ := ih hr
      rcases Nat.le_total (named b a) (top b r) with h | h
      · exact ⟨j, List.mem_cons_of_mem _ hj, by rw [e, Nat.max_eq_right h]⟩
      · exact ⟨a, by simp, by rw [Nat.max_eq_left h]⟩

theorem somebody_is_first (b : List Nat) : 0 < (first b).length := by
  obtain ⟨j, hj, e⟩ := top_is_reached b eight (by decide)
  exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hj, by simp [e]⟩)

theorem producer_is_first (b : List Nat) : producer b ∈ first b := by
  have h := Nat.mod_lt b.sum (somebody_is_first b)
  unfold producer
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  exact List.getElem_mem h

/-- whatever the ballots say, there is a producer, and it is one of the eight -/
theorem one_of_the_eight (b : List Nat) : producer b ∈ eight :=
  (List.mem_filter.mp (producer_is_first b)).1

/-- nobody was named more often than the producer -/
theorem nobody_named_more (b : List Nat) : ∀ j ∈ eight, named b j ≤ named b (producer b) := by
  intro j hj
  have h := (List.mem_filter.mp (producer_is_first b)).2
  rw [beq_iff_eq] at h
  rw [h]; exact named_le_top b eight j hj

theorem top_perm {b c : List Nat} (p : b.Perm c) : ∀ l, top b l = top c l := by
  intro l; induction l with
  | nil => rfl
  | cons a r ih => simp only [top, named, ih, p.count_eq]

/-- it does not matter in what order the ballots are read -/
theorem order_does_not_matter {b c : List Nat} (p : b.Perm c) : producer b = producer c := by
  have f : first b = first c := by simp only [first, named, top_perm p, p.count_eq]
  have s : b.sum = c.sum := p.sum_nat
  simp only [producer, f, s]


/- The ballots as they came, from Iota (1) to Tessera (8). -/
def ballots : List Nat := [5, 5, 5, 5, 2, 5, 5, 5]

theorem one_each : ballots.length = 8 := by decide
theorem all_name_one_of_the_eight : ∀ j ∈ ballots, j ∈ eight := by decide
theorem nobody_names_themselves : ∀ i, i < 8 → ballots.getD i 0 ≠ i + 1 := by decide

/-- Lemma -/
theorem the_producer : producer ballots = 5 := by decide

#print axioms the_producer
