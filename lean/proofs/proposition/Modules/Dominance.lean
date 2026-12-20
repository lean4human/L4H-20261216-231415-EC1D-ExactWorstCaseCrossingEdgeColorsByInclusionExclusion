import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

namespace GridDominance
open Finset

lemma smaller {a b i j M : ℕ} {t x W D : ℝ}
    (hD : 1 ≤ D) (hx : 2*D < |x|) (hW : |x| ≤ W)
    (ht : 2*D*W^M < t) (hb : b ≤ M) (hj' : j ≤ M)
    (h : a*(M+1)+b < i*(M+1)+j) :
    2*D * |t^a*x^b| ≤ |t^i*x^j| := by
  have hd : 0 < D := by linarith
  have h1 : 1 ≤ |x| := by linarith
  have hw : 1 ≤ W := h1.trans hW
  have ht1 : 1 ≤ t := by nlinarith [one_le_pow₀ hw (n := M)]
  rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_pow, abs_pow, abs_of_pos (by linarith : 0 < t)]
  by_cases ha : a < i
  · have hxb : |x|^b ≤ W^M := (pow_le_pow_left₀ (abs_nonneg x) hW b).trans
      (pow_le_pow_right₀ hw hb)
    calc
      _ = t^a * (2*D * |x|^b) := by ring
      _ ≤ t^a * t := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left hxb (by positivity : 0 ≤ 2*D)).trans ht.le)
        (by positivity)
      _ = t^(a+1) := (pow_succ t a).symm
      _ ≤ t^i := pow_le_pow_right₀ ht1 ha
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_pow₀ h1)
  have hi : i ≤ a := by omega
  have hj : b < j := by
    have hh := Nat.mul_le_mul_right (M+1) hi
    omega
  have ha' : i = a ∨ i < a := by omega
  -- The caller also bounds the leading term's second exponent.
  rcases ha' with he|hlt
  · subst i
    calc
      _ = t^a * (|x|^b * (2*D)) := by ring
      _ ≤ t^a * (|x|^b * |x|) := by gcongr
      _ = t^a * |x|^(b+1) := by rw [pow_succ]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 hj) (by positivity)
  · have hbad := Nat.mul_le_mul_right (M+1) (show i+1 ≤ a from hlt)
    rw [Nat.add_mul, one_mul] at hbad
    omega

lemma score_unique {a b i j M : ℕ} (hb : b ≤ M) (hj : j ≤ M)
    (he : a*(M+1)+b = i*(M+1)+j) : a = i ∧ b = j := by
  rcases lt_trichotomy a i with h|h|h
  · have ht := Nat.mul_le_mul_right (M+1) (show a+1 ≤ i from h)
    rw [Nat.add_mul, one_mul] at ht
    omega
  · subst i
    omega
  · have ht := Nat.mul_le_mul_right (M+1) (show i+1 ≤ a from h)
    rw [Nat.add_mul, one_mul] at ht
    omega

lemma main_term {α : Type*} (s : Finset α) (c : α → ℤ) (a b : α → ℕ)
    (i j : ℕ) (h : ∀ u ∈ s, a u = i ∧ b u = j) (t x : ℝ) :
    ∑ u ∈ s, (c u : ℝ) * (t^a u*x^b u) =
      ((∑ u ∈ s, c u : ℤ) : ℝ) * (t^i*x^j) := by
  rw [Int.cast_sum, sum_mul]
  exact sum_congr rfl fun u hu => by rw [(h u hu).1,(h u hu).2]

lemma no_zero {α : Type*} (c : α → ℤ) (a b : α → ℕ) {M : ℕ}
    (hb : ∀ u, b u ≤ M) {t x W D : ℝ}
    (hD : 1 ≤ D) (hx : 2*D < |x|) (hW : |x| ≤ W)
    (ht : 2*D*W^M < t) (s : Finset α)
    (hc : ∑ u ∈ s, |(c u : ℝ)| ≤ D)
    (h0 : ∑ u ∈ s, (c u : ℝ) * ((0:ℝ)^a u*1^b u) ≠ 0) :
    ∑ u ∈ s, (c u : ℝ) * (t^a u*x^b u) ≠ 0 := by
  classical
  let f (u : α) := a u*(M+1)+b u
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    have hs : s.Nonempty := by
      by_contra! h
      simp [h] at h0
    obtain ⟨v,hv,hm⟩ := exists_max_image s f hs
    let p (u : α) := f u = f v
    let top := s.filter p
    let rest := s.filter (fun u => ¬p u)
    have ht' : ∀ u ∈ top, a u = a v ∧ b u = b v :=
      fun u hu => score_unique (hb u) (hb v) (mem_filter.mp hu).2
    have eq (y z : ℝ) :
        ∑ u ∈ s, (c u : ℝ) * (y^a u*z^b u) =
          ((∑ u ∈ top, c u : ℤ) : ℝ) * (y^a v*z^b v) +
          ∑ u ∈ rest, (c u : ℝ) * (y^a u*z^b u) := by
      rw [← main_term top c a b _ _ ht' y z]
      exact (sum_filter_add_sum_filter_not s p _).symm
    rw [eq] at h0 ⊢
    have hsub : rest ⊆ s := filter_subset _ _
    have hcr : ∑ u ∈ rest, |(c u : ℝ)| ≤ D :=
      (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)).trans hc
    by_cases hz : ∑ u ∈ top, c u = 0
    · have hss : rest ⊂ s := ⟨hsub, fun h => (mem_filter.mp (h hv)).2 rfl⟩
      simp only [hz,Int.cast_zero,zero_mul,zero_add] at h0 ⊢
      exact ih rest hss hcr h0
    have hmag : 1 ≤ |((∑ u ∈ top, c u : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hz
    have hd : 0 < D := by linarith
    have hw : 0 < W := by linarith
    have ht0 : 0 < t := lt_trans (by positivity) ht
    have hx0 : 0 < |x| := by linarith
    let z := |t^a v*x^b v|
    have hz0 : 0 < z := by
      unfold z
      rw [abs_mul,abs_pow,abs_pow,abs_of_pos ht0]
      positivity
    have bound :
        2*D * |∑ u ∈ rest, (c u : ℝ) * (t^a u*x^b u)| ≤ D*z := by
      calc
        _ ≤ 2*D * (∑ u ∈ rest, |(c u : ℝ) * (t^a u*x^b u)|) :=
          mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ (∑ u ∈ rest, |(c u : ℝ)|) * z := by
          rw [mul_sum, sum_mul]
          refine sum_le_sum fun u hu => ?_
          obtain ⟨hum,hne⟩ := mem_filter.mp hu
          have hl : f u < f v := lt_of_le_of_ne (hm u hum) hne
          rw [abs_mul, mul_left_comm]
          exact mul_le_mul_of_nonneg_left
            (smaller hD hx hW ht (hb u) (hb v) hl) (abs_nonneg _)
        _ ≤ _ := mul_le_mul_of_nonneg_right hcr hz0.le
    intro he
    rw [eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans he), abs_neg, abs_mul] at bound
    change 2*D * (_ * z) ≤ D*z at bound
    have hsz := mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left hz0.le hmag) (by positivity : 0 ≤ 2*D)
    nlinarith [hsz.trans bound, mul_pos hd hz0]

end GridDominance
