module

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Range
public import Mathlib.Order.Bounds.Basic

/-!
# The visible maximum of runs

Lemma 4.4, DOI 10.5281/zenodo.22876520.
Use a table of full run lengths indexed by the number of symbols strictly
before each start. A zero at index i means that no run starts at position
i + 1. The estimates also allow overlapping intervals.
-/
open Finset
namespace LatticeFlows
@[expose] public section

def announced (L : ℕ → ℕ) (j : ℕ) : ℕ := (range (j+1)).sup L

def visible (L : ℕ → ℕ) (m : ℕ) : ℕ :=
  (range m).sup (fun i => min (L i) (m-i))

theorem visible_le_announced (L : ℕ → ℕ) (j : ℕ) :
    visible L (j+1) ≤ announced L j := by
  apply Finset.sup_le
  intro i hi
  exact le_sup_of_le hi (min_le_left _ _)

theorem visible_le_prefix (L : ℕ → ℕ) (m : ℕ) : visible L m ≤ m := by
  apply Finset.sup_le
  intro i _
  exact (min_le_right _ _).trans (Nat.sub_le _ _)

/-- The exact universal delay for a positive length bound is B-1. -/
theorem visible_delay {L : ℕ → ℕ} {B h j : ℕ}
    (hh : h ≤ j) (hb : h + B ≤ j + 1) (bound : ∀ i ≤ h, L i ≤ B) :
    announced L h ≤ visible L (j+1) := by
  apply Finset.sup_le
  intro i hi
  have hi' : i ≤ h := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have h1 : i ∈ range (j+1) := mem_range.mpr (by omega)
  have h2 := bound i hi'
  exact le_sup_of_le (f := fun k => min (L k) (j+1-k)) h1 (le_min le_rfl (by omega))

theorem sharper_sandwich {L : ℕ → ℕ} {B j : ℕ} (hB : 0 < B) (hj : B ≤ j+1)
    (bound : ∀ i ≤ j, L i ≤ B) :
    announced L (j+1-B) ≤ visible L (j+1) ∧ visible L (j+1) ≤ announced L j :=
  ⟨visible_delay (B := B) (by omega) (by omega) (fun i h => bound i (by omega)),
   visible_le_announced L j⟩

/-- The original inequality also covers a table with B = 0. -/
theorem sandwich {L : ℕ → ℕ} {B j n : ℕ} (hj : B ≤ j) (hn : j ≤ n)
    (bound : ∀ i ≤ n, L i ≤ B) :
    announced L (j-B) ≤ visible L (j+1) ∧ visible L (j+1) ≤ announced L j :=
  ⟨visible_delay (B := B) (by omega) (by omega) (fun i h => bound i (by omega)),
   visible_le_announced L j⟩

theorem delay_optimal {B d : ℕ} (hd : d+1 < B) :
    ∃ (L : ℕ → ℕ) (j : ℕ), (∀ i, L i ≤ B) ∧ B ≤ j ∧
      visible L (j+1) < announced L (j-d) := by
  let L := fun i : ℕ => if i = B then B else if i < B then 1 else 0
  refine ⟨L,B+d,?_,by omega,?_⟩
  · intro i
    dsimp [L]
    split_ifs <;> omega
  have h : B ≤ announced L (B+d-d) :=
    le_sup_of_le (f := L) (b := B) (mem_range.mpr (by omega)) (by simp [L])
  have upper : visible L (B+d+1) ≤ d+1 := by
    apply Finset.sup_le
    intro i _
    by_cases h' : i < B
    · apply (min_le_left _ _).trans
      simp [L,h',h'.ne]
    · exact (min_le_right _ _).trans (by omega)
  exact (lt_of_le_of_lt upper hd).trans_le h

/-- A level is visible if and only if some qualifying run has had time to
display that many symbols. There is no bound on the full lengths here. -/
theorem crossing {L : ℕ → ℕ} {k m : ℕ} (hk : 0 < k) :
    k ≤ visible L m ↔ ∃ i, k ≤ L i ∧ i+k ≤ m := by
  constructor
  · intro h
    by_contra! hx
    have small : visible L m ≤ k-1 := by
      apply Finset.sup_le
      intro i _
      by_cases hi : k ≤ L i
      · have := hx i hi
        exact (min_le_right _ _).trans (by omega)
      · exact (min_le_left _ _).trans (by omega)
    omega
  · rintro ⟨i,hi,hm⟩
    exact le_sup_of_le (b := i) (f := fun r => min (L r) (m-r))
      (mem_range.mpr (by omega)) (le_min hi (by omega))

theorem first_hit {L : ℕ → ℕ} {k τ : ℕ} (hk : 0 < k)
    (hτ : IsLeast {s : ℕ | 1 ≤ s ∧ k ≤ L (s-1)} τ) :
    IsLeast {m : ℕ | k ≤ visible L m} (τ+k-1) := by
  obtain ⟨⟨hτ, hL⟩, hmin⟩ := hτ
  constructor
  · exact (crossing hk).mpr ⟨τ-1, hL, by omega⟩
  · intro m hm
    obtain ⟨i,hi,hm⟩ := (crossing hk).mp hm
    have ht : τ ≤ i+1 := hmin (show 1 ≤ i+1 ∧ k ≤ L (i+1-1) from ⟨by omega,by simpa⟩)
    omega

end
end LatticeFlows
