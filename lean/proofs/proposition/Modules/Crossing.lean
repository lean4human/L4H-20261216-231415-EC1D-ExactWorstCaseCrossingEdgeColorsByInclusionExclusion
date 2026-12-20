import Target
import Mathlib.Tactic.Ring

namespace Crossing

noncomputable def lift {b : ℕ} (c : Cell75 b) : Pt75 :=
  ((c.1.val : ℝ), (c.2.val : ℝ))

private theorem lift_injective {b : ℕ} : Function.Injective (lift (b := b)) := by
  intro x y h
  have hx : (x.1.val : ℝ) = y.1.val := congrArg Prod.fst h
  have hy : (x.2.val : ℝ) = y.2.val := congrArg Prod.snd h
  exact Prod.ext (Fin.ext (by exact_mod_cast hx)) (Fin.ext (by exact_mod_cast hy))

private theorem turn_lift {b : ℕ} (a p q : Cell75 b) :
    turn75 (lift a) (lift p) (lift q) = (gridTurn75 a p q : ℝ) := by
  simp [turn75, gridTurn75, lift]

theorem general {n b : ℕ} (p : Fin n → Cell75 b) (h : gridGeneral75 p = true) :
    general75 (lift ∘ p) := by
  unfold gridGeneral75 at h
  obtain ⟨hinj, ht⟩ := of_decide_eq_true h
  constructor
  · intro i j hij
    exact by_contra fun hn => hinj i j hn (lift_injective hij)
  · intro i j k hij hik hjk
    simp only [Function.comp_apply, turn_lift]
    exact_mod_cast ht i j k hij hik hjk

private theorem weights {x y : ℝ} (h : x * y < 0) :
    0 < y / (y - x) ∧ 0 < -x / (y - x) ∧ y / (y - x) + -x / (y - x) = 1 := by
  have pos : 0 < y / (y - x) ∧ 0 < -x / (y - x) := by
    rcases mul_neg_iff.mp h with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · have hn := sub_neg.mpr (hy.trans hx)
      exact ⟨div_pos_of_neg_of_neg hy hn, div_pos_of_neg_of_neg (neg_neg_of_pos hx) hn⟩
    · have hp := sub_pos.mpr (hx.trans hy)
      exact ⟨div_pos hy hp, div_pos (neg_pos.mpr hx) hp⟩
  refine ⟨pos.1, pos.2, ?_⟩
  rw [← add_div, ← sub_eq_add_neg]
  apply div_self
  intro he
  rw [he, div_zero] at pos
  exact lt_irrefl _ pos.1

private theorem intersect (a b c d : Pt75)
    (h : turn75 a b c * turn75 a b d < 0)
    (g : turn75 c d a * turn75 c d b < 0) :
    (openSegment ℝ a b ∩ openSegment ℝ c d).Nonempty := by
  let x := turn75 c d a
  let y := turn75 c d b
  let u := turn75 a b c
  let v := turn75 a b d
  obtain ⟨ha, hb, hab⟩ := weights g
  obtain ⟨hc, hd, hcd⟩ := weights h
  refine ⟨(v / (v - u)) • c + (-u / (v - u)) • d,
    ⟨_, _, ha, hb, hab, ?_⟩, ⟨_, _, hc, hd, hcd, rfl⟩⟩
  have den : v - u = -(y - x) := by unfold x y u v turn75; ring
  apply Prod.ext
  · change y / (y - x) * a.1 + -x / (y - x) * b.1 =
      v / (v - u) * c.1 + -u / (v - u) * d.1
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div,
      ← add_div, ← add_div, den, div_neg, ← neg_div]
    congr 1
    unfold x y u v turn75
    ring
  · change y / (y - x) * a.2 + -x / (y - x) * b.2 =
      v / (v - u) * c.2 + -u / (v - u) * d.2
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div,
      ← add_div, ← add_div, den, div_neg, ← neg_div]
    congr 1
    unfold x y u v turn75
    ring

theorem meet {n b : ℕ} (p : Fin n → Cell75 b) {e f : Edge75 n}
    (h : gridCross75 p e f = true) : crosses75 (lift ∘ p) e f := by
  unfold gridCross75 at h
  obtain ⟨hne, _, _, _, hg, hh⟩ := of_decide_eq_true h
  refine ⟨fun he => hne (congrArg (fun i : Edge75 n => i.val.1) he), ?_⟩
  unfold inside75
  apply intersect
  · simp only [Function.comp_apply, turn_lift]
    exact_mod_cast hg
  · simp only [Function.comp_apply, turn_lift]
    exact_mod_cast hh

end Crossing
