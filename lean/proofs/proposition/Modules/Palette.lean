import Target
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Find

namespace Palette

def Adequate (n k : ℕ) : Prop :=
  ∀ p : Fin n → Cell75 (side75 n), gridGeneral75 p = true →
    ∃ col : Edge75 n → Fin k, ∀ e f, gridCross75 p e f = true → col e ≠ col f

private lemma proper_iff {n b k : ℕ} (p : Fin n → Cell75 b) (c : Edge75 n → Fin k) :
    colorProduct75 p c ≠ 0 ↔ ∀ e f, gridCross75 p e f = true → c e ≠ c f := by
  constructor
  · intro hn e f hef heq
    apply hn
    unfold colorProduct75
    apply Finset.prod_eq_zero (Finset.mem_univ e)
    apply Finset.prod_eq_zero (Finset.mem_univ f)
    simp [hef, heq]
  · intro hc
    suffices colorProduct75 p c = 1 by rw [this]; decide
    apply Finset.prod_eq_one
    intro e _
    apply Finset.prod_eq_one
    intro f _
    by_cases h : gridCross75 p e f = true
    · simp [h, hc e f h]
    · simp [h]

private lemma colorable_iff {n b : ℕ} (p : Fin n → Cell75 b) (k : ℕ) :
    colorTotal75 p k ≠ 0 ↔
      ∃ col : Edge75 n → Fin k, ∀ e f, gridCross75 p e f = true → col e ≠ col f := by
  constructor
  · intro hn
    by_contra h
    apply hn
    apply Finset.sum_eq_zero
    intro c _
    by_contra hc
    exact h ⟨c, (proper_iff p c).mp hc⟩
  · rintro ⟨c, hc⟩ h
    have hle : colorProduct75 p c ≤ colorTotal75 p k :=
      Finset.single_le_sum (f := colorProduct75 p) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ c)
    exact (proper_iff p c).mpr hc (Nat.eq_zero_of_le_zero (h ▸ hle))

private lemma adequate_mono {n j k : ℕ} (h : j ≤ k) (hj : Adequate n j) :
    Adequate n k := by
  intro p hp
  obtain ⟨c, hc⟩ := hj p hp
  refine ⟨fun e => Fin.castLE h (c e), fun e f hef hEq => hc e f hef ?_⟩
  have he := congrArg (fun x : Fin k => x.val) hEq
  exact Fin.ext he

private lemma all_edges (n : ℕ) : Adequate n (Fintype.card (Edge75 n)) := by
  intro p _
  refine ⟨Fintype.equivFin _, ?_⟩
  intro e f hef h
  obtain rfl := (Fintype.equivFin _).injective h
  simp [gridCross75] at hef

private lemma failure_cost (n k m : ℕ) (hm : Adequate n k ↔ m ≤ k) :
    (1 - ∏ p : Fin n → Cell75 (side75 n),
      (if gridGeneral75 p && (colorTotal75 p k == 0) then 0 else 1) : ℕ) =
      if k < m then 1 else 0 := by
  by_cases h : k < m
  · have hbad : ¬ Adequate n k := fun a => h.not_ge (hm.mp a)
    unfold Adequate at hbad
    obtain ⟨p, hp⟩ := not_forall.mp hbad
    have hgen : gridGeneral75 p = true := by
      by_contra hng
      exact hp (fun h' => (hng h').elim)
    have hzero : colorTotal75 p k = 0 := by
      by_contra hn
      exact hp (fun _ => (colorable_iff p k).mp hn)
    rw [ite_eq_left h, Finset.prod_eq_zero (Finset.mem_univ p) (by simp [hgen, hzero])]
    rfl
  · have hgood := hm.mpr (le_of_not_gt h)
    rw [ite_eq_right h]
    suffices (∏ p : Fin n → Cell75 (side75 n),
        (if gridGeneral75 p && (colorTotal75 p k == 0) then 0 else 1) : ℕ) = 1 by
      rw [this]
    apply Finset.prod_eq_one
    intro p _
    by_cases hgen : gridGeneral75 p = true
    · have hn := (colorable_iff p k).mpr (hgood p hgen)
      simp [hgen, hn]
    · simp [hgen]

theorem threshold (n k : ℕ) : Adequate n k ↔ count75 n ≤ k := by
  classical
  have hex : ∃ j, Adequate n j := ⟨_, all_edges n⟩
  let m := Nat.find hex
  have cutoff (j : ℕ) : Adequate n j ↔ m ≤ j :=
    ⟨fun h => Nat.find_min' hex h, fun h => adequate_mono h (Nat.find_spec hex)⟩
  have hmax : m ≤ Fintype.card (Edge75 n) := (cutoff _).mp (all_edges n)
  have hfilter :
      (Finset.range (Fintype.card (Edge75 n))).filter (fun i => i < m) =
        Finset.range m := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨And.right, fun h => ⟨lt_of_lt_of_le h hmax, h⟩⟩
  have hc : count75 n = m := by
    unfold count75
    calc
      _ = ∑ i ∈ Finset.range (Fintype.card (Edge75 n)), if i < m then 1 else 0 :=
        Finset.sum_congr rfl fun i _ => failure_cost n i m (cutoff i)
      _ = m := by
        rw [← Finset.sum_filter, hfilter]
        simp
  rw [hc]
  exact cutoff k

end Palette
