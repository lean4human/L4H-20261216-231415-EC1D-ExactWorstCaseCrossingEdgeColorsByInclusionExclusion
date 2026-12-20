import Target
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

noncomputable section
open Finset
namespace GridOpt

abbrev Tri (n : ℕ) := Fin n × Fin n × Fin n
abbrev Var (n : ℕ) := (Fin n × Bool) ⊕ Tri n

variable {n : ℕ}

def pt (x : Var n → ℝ) (i : Fin n) : Pt75 := (x (.inl (i,false)), x (.inl (i,true)))

def sign (p : Fin n → Pt75) (i j k : Fin n) : ℤ :=
  if 0 < turn75 (p i) (p j) (p k) then 1 else -1

private def good (a : Tri n) : Prop :=
  a.1 ≠ a.2.1 ∧ a.1 ≠ a.2.2 ∧ a.2.1 ≠ a.2.2

private instance (a : Tri n) : Decidable (good a) := by unfold good; infer_instance

private def sg (p : Fin n → Pt75) (a : Tri n) : ℤ :=
  if good a then sign p a.1 a.2.1 a.2.2 else 0

private def req (a : Tri n) : ℤ := if good a then 1 else 0

private def delta (x : Var n → ℝ) (a : Tri n) : ℝ :=
  turn75 (pt x a.1) (pt x a.2.1) (pt x a.2.2)

private def res (p : Fin n → Pt75) (a : Tri n) (x : Var n → ℝ) : ℝ :=
  (sg p a : ℝ) * delta x a - req a - x (.inr a) * x (.inr a)

private def penalty (p : Fin n → Pt75) (x : Var n → ℝ) : ℝ :=
  ∑ a, (res p a x)^2

private def norm6 {I : Type} [Fintype I] (x : I → ℝ) : ℝ := ∑ i, x i ^ 6

section Encoding
variable {I J L : Type} [Fintype I]

private def Rep (d h : ℕ) (f : J → (I → ℝ) → ℝ) : Prop :=
  ∃ (T : Type) (_ : Fintype T) (c : J → T → ℤ) (e : J → T → I → ℕ),
    (∀ j u, ∑ i, e j u i ≤ d) ∧
    (∀ j, ∑ u, (c j u).natAbs ≤ h) ∧
    ∀ j x, f j x = ∑ u, (c j u : ℝ) * ∏ i, x i ^ e j u i

variable {d h d' h' : ℕ} {f g : J → (I → ℝ) → ℝ}

private lemma Rep.const (c : J → ℤ) (hc : ∀ j, (c j).natAbs ≤ h) :
    Rep (I := I) d h (fun j _ => (c j : ℝ)) := by
  refine ⟨Unit, inferInstance, fun j _ => c j, fun _ _ _ => 0, ?_, ?_, ?_⟩
  · simp
  · simpa using hc
  · simp

private lemma Rep.var [DecidableEq I] (k : J → I) :
    Rep 1 1 (fun j (x : I → ℝ) => x (k j)) := by
  refine ⟨Unit, inferInstance, fun _ _ => 1,
    fun j _ i => if i = k j then 1 else 0, ?_, ?_, ?_⟩
  · simp
  · simp
  · intro j x
    simp

private lemma Rep.add (hf : Rep d h f) (hg : Rep d h' g) :
    Rep d (h+h') (fun j x => f j x + g j x) := by
  obtain ⟨S, si, c, e, hd, hc, he⟩ := hf
  obtain ⟨T, ti, b, l, hd', hb, hl⟩ := hg
  refine ⟨S ⊕ T, inferInstance, fun j => Sum.elim (c j) (b j),
    fun j => Sum.elim (e j) (l j), ?_, ?_, ?_⟩
  · rintro j (u|u)
    · exact hd j u
    · exact hd' j u
  · intro j
    rw [Fintype.sum_sum_type]
    exact Nat.add_le_add (hc j) (hb j)
  · intro j x
    rw [Fintype.sum_sum_type]
    exact congrArg₂ (· + ·) (he j x) (hl j x)

private lemma Rep.neg (hf : Rep d h f) :
    Rep d h (fun j x => -f j x) := by
  obtain ⟨S, si, c, e, hd, hc, he⟩ := hf
  refine ⟨S, si, fun j u => -c j u, e, hd, ?_, ?_⟩
  · simpa using hc
  · intro j x
    simp [he, ← Finset.sum_neg_distrib]

private lemma Rep.sub (hf : Rep d h f) (hg : Rep d h' g) :
    Rep d (h+h') (fun j x => f j x - g j x) := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg

private lemma Rep.mul (hf : Rep d h f) (hg : Rep d' h' g) :
    Rep (d+d') (h*h') (fun j x => f j x * g j x) := by
  obtain ⟨S, si, c, e, hd, hc, he⟩ := hf
  obtain ⟨T, ti, b, l, hd', hb, hl⟩ := hg
  refine ⟨S × T, inferInstance, fun j u => c j u.1 * b j u.2,
    fun j u i => e j u.1 i + l j u.2 i, ?_, ?_, ?_⟩
  · intro j u
    rw [Finset.sum_add_distrib]
    exact Nat.add_le_add (hd j _) (hd' j _)
  · intro j
    simp only [Fintype.sum_prod_type, Int.natAbs_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    exact Nat.mul_le_mul (hc j) (hb j)
  · intro j x
    change f j x * g j x = _
    rw [he, hl, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [Int.cast_mul, pow_add, Finset.prod_mul_distrib]
    ring

private lemma Rep.sum [Fintype L] {f : J × L → (I → ℝ) → ℝ} (hf : Rep d h f) :
    Rep d (Fintype.card L * h) (fun j x => ∑ a, f (j,a) x) := by
  obtain ⟨S, si, c, e, hd, hc, he⟩ := hf
  refine ⟨L × S, inferInstance, fun j u => c (j,u.1) u.2,
    fun j u => e (j,u.1) u.2, fun _ _ => hd _ _, ?_, ?_⟩
  · intro j
    rw [Fintype.sum_prod_type]
    simpa using Finset.sum_le_sum (s := Finset.univ)
      (fun (i : L) _ => hc (j,i))
  · intro j x
    simp only [Fintype.sum_prod_type, he]

end Encoding

private def step (i : Var n) (x : Var n → ℝ) (z : ℝ) (k : Var n) : ℝ :=
  x k + z * (if k = i then 1 else 0)

private lemma step_zero (i : Var n) (x : Var n → ℝ) : step i x 0 = x := by
  ext k
  simp [step]

private lemma step_deriv (i : Var n) (x : Var n → ℝ) (k : Var n) :
    HasDerivAt (fun z => step i x z k) (if k = i then 1 else 0) 0 := by
  simpa [step] using
    (((hasDerivAt_id' (0 : ℝ)).mul_const (if k = i then (1 : ℝ) else 0)).const_add (x k))

private abbrev Row (n : ℕ) := Var n × Tri n

private def Jet (d h d' h' : ℕ) (f : Row n → (Var n → ℝ) → ℝ) : Prop :=
  Rep d h f ∧ ∃ g, Rep d' h' g ∧
    ∀ j x, HasDerivAt (fun z => f j (step j.1 x z)) (g j x) 0

section Jets
variable {d h l u v : ℕ} {f g : Row n → (Var n → ℝ) → ℝ}

private lemma Jet.var (k : Row n → Var n) :
    Jet 1 1 0 1 (fun j x => x (k j)) := by
  let c : Row n → ℤ := fun j => if k j = j.1 then 1 else 0
  refine ⟨Rep.var k, fun j _ => (c j : ℝ), Rep.const c ?_, ?_⟩
  · intro j
    unfold c
    split <;> simp
  · intro j x
    simpa [c] using step_deriv j.1 x (k j)

private lemma Jet.sub (hf : Jet d h l u f) (hg : Jet d h l u g) :
    Jet d (h+h) l (u+u) (fun j x => f j x - g j x) := by
  obtain ⟨rf, df, rdf, hdf⟩ := hf
  obtain ⟨rg, dg, rdg, hdg⟩ := hg
  exact ⟨rf.sub rg, _, rdf.sub rdg, fun j x => (hdf j x).sub (hdg j x)⟩

private lemma Jet.prod (hf : Jet 1 h 0 h f) (hg : Jet 1 h 0 h g) :
    Jet 2 (h*h) 1 (h*h+h*h) (fun j x => f j x * g j x) := by
  obtain ⟨rf, df, rdf, hdf⟩ := hf
  obtain ⟨rg, dg, rdg, hdg⟩ := hg
  refine ⟨rf.mul rg, _, (rdf.mul rg).add (rf.mul rdg), ?_⟩
  intro j x
  have hprod := (hdf j x).fun_mul (hdg j x)
  simp only [step_zero] at hprod
  exact hprod

private lemma Jet.scale (hf : Jet d h l u f) (c : Row n → ℤ)
    (hc : ∀ j, (c j).natAbs ≤ 1) :
    Jet d h l u (fun j x => (c j : ℝ) * f j x) := by
  obtain ⟨rf, df, rdf, hdf⟩ := hf
  have rc := Rep.const (I := Var n) (d := 0) c hc
  refine ⟨?_, fun j x => (c j : ℝ) * df j x, ?_, fun j x => (hdf j x).const_mul _⟩
  · simpa only [zero_add, one_mul] using rc.mul rf
  · simpa only [zero_add, one_mul] using rc.mul rdf

private lemma Jet.subConst (hf : Jet d h l u f) (c : Row n → ℤ)
    (hc : ∀ j, (c j).natAbs ≤ 1) :
    Jet d (h+1) l u (fun j x => f j x - (c j : ℝ)) := by
  obtain ⟨rf, df, rdf, hdf⟩ := hf
  exact ⟨rf.sub (Rep.const c hc), df, rdf, fun j x => (hdf j x).sub_const _⟩

end Jets

private lemma residual_jet (p : Fin n → Pt75) :
    Jet 2 10 1 18 (fun (j : Row n) x => res p j.2 x) := by
  have h (b : Bool) (k : Tri n → Fin n) :=
    (Jet.var (fun j : Row n => .inl (k j.2, b))).sub
      (Jet.var (fun j : Row n => .inl (j.2.1, b)))
  have h₁ := (h false (fun a => a.2.1)).prod (h true (fun a => a.2.2))
  have h₂ := (h true (fun a => a.2.1)).prod (h false (fun a => a.2.2))
  have h₃ := (h₁.sub h₂).scale (fun j => sg p j.2) (by
    intro j
    unfold sg sign
    split_ifs <;> simp)
  have h₄ := h₃.subConst (fun j => req j.2) (by
    intro j
    unfold req
    split <;> simp)
  have h₅ := Jet.var (fun j : Row n => .inr j.2)
  obtain ⟨r, f, rf, hf⟩ := h₄
  obtain ⟨s, g, rg, hg⟩ := h₅.prod h₅
  exact ⟨r.sub s, _, rf.sub rg, fun j x => (hf j x).sub (hg j x)⟩

private lemma gradient (p : Fin n → Pt75) :
    ∃ g : Var n → (Var n → ℝ) → ℝ,
      Rep 3 (Fintype.card (Tri n) * 360) g ∧
      ∀ i x, HasDerivAt (fun z => penalty p (step i x z)) (g i x) 0 := by
  obtain ⟨r, d, rd, hd⟩ := residual_jet p
  have two : Rep 0 2 (fun (_ : Row n) (_ : Var n → ℝ) => (2 : ℝ)) := by
    simpa using Rep.const (I := Var n) (d := 0) (h := 2) (fun _ : Row n => 2)
      (by simp)
  refine ⟨_, ((two.mul r).mul rd).sum, ?_⟩
  intro i x
  unfold penalty
  apply HasDerivAt.fun_sum
  intro a _
  simpa only [step_zero, Nat.cast_ofNat, Nat.reduceSub, pow_one] using
    (hd (i,a) x).fun_pow 2

private lemma feasible (p : Fin n → Pt75) (hp : general75 p) :
    ∃ u : Var n → ℝ, penalty p u = 0 := by
  let aVal := fun a : Tri n => turn75 (p a.1) (p a.2.1) (p a.2.2)
  let M := 1 + ∑ a, |aVal a|⁻¹
  have hs : 0 ≤ ∑ a, |aVal a|⁻¹ :=
    Finset.sum_nonneg fun _ _ => inv_nonneg.mpr (abs_nonneg _)
  have hM : 1 ≤ M := by dsimp [M]; linarith
  let w : Var n → ℝ := Sum.elim
    (fun z => M * (if z.2 then (p z.1).2 else (p z.1).1)) (fun _ => 0)
  have hd (a : Tri n) : delta w a = M ^ 2 * aVal a := by
    simp [delta, turn75, pt, w, aVal]
    ring
  have hr (a : Tri n) : 0 ≤ (sg p a : ℝ) * delta w a - req a := by
    by_cases h : good a
    · have hv : aVal a ≠ 0 := hp.2 _ _ _ h.1 h.2.1 h.2.2
      have ha := abs_pos.mpr hv
      have hi : |aVal a|⁻¹ ≤ M := by
        have ht : |aVal a|⁻¹ ≤ ∑ b, |aVal b|⁻¹ :=
          Finset.single_le_sum (f := fun b => |aVal b|⁻¹)
            (fun _ _ => inv_nonneg.mpr (abs_nonneg _)) (Finset.mem_univ a)
        dsimp [M]
        linarith
      have hv' : 1 ≤ M ^ 2 * |aVal a| := by
        calc
          1 = |aVal a|⁻¹ * |aVal a| := (inv_mul_cancel₀ ha.ne').symm
          _ ≤ _ := mul_le_mul_of_nonneg_right
            (hi.trans (le_self_pow₀ hM (by decide))) ha.le
      rw [hd, sg, req, ite_eq_left h, ite_eq_left h, Int.cast_one]
      unfold sign
      change 0 ≤ (↑(if 0 < aVal a then (1 : ℤ) else -1) : ℝ) * _ - 1
      split
      next hpos =>
        rw [abs_of_pos hpos] at hv'
        push_cast
        linarith
      next hneg =>
        rw [abs_of_nonpos (le_of_not_gt hneg)] at hv'
        push_cast
        linarith
    · simp [sg, req, h]
  let u : Var n → ℝ := Sum.elim (fun z => w (.inl z))
    (fun a => Real.sqrt ((sg p a : ℝ) * delta w a - req a))
  refine ⟨u, Finset.sum_eq_zero fun a _ => ?_⟩
  have e : delta u a = delta w a := rfl
  have et : u (.inr a) = Real.sqrt ((sg p a : ℝ) * delta w a - req a) := rfl
  rw [res, e, et, ← sq, Real.sq_sqrt (hr a), sub_self, zero_pow (by decide : 2 ≠ 0)]

private def objective (p : Fin n → Pt75) (t : ℝ) (x : Var n → ℝ) :=
  6 * t * penalty p x + norm6 x

private lemma norm6_nonneg (x : Var n → ℝ) : 0 ≤ norm6 x :=
  Finset.sum_nonneg fun _ _ => by positivity

private lemma penalty_nonneg (p : Fin n → Pt75) (x : Var n → ℝ) :
    0 ≤ penalty p x := Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma bounded (p : Fin n → Pt75) (t : ℝ) (ht : 0 < t) (x : Var n → ℝ)
    (i : Var n) : |x i| ≤ 1 + objective p t x := by
  have h6 : x i ^ 6 ≤ norm6 x :=
    Finset.single_le_sum (f := fun j => x j ^ 6)
      (fun _ _ => by positivity) (Finset.mem_univ i)
  have hp := mul_nonneg (show 0 ≤ 6*t by positivity) (penalty_nonneg p x)
  unfold objective
  by_cases h : 1 ≤ |x i|
  · have h' := le_self_pow₀ h (by decide : (6 : ℕ) ≠ 0)
    rw [Even.pow_abs (by decide : Even 6)] at h'
    linarith
  · linarith [norm6_nonneg x]

private lemma global_min (p : Fin n → Pt75) (u : Var n → ℝ) (hu : penalty p u = 0)
    (t : ℝ) (ht : 0 < t) : ∃ x, ∀ y, objective p t x ≤ objective p t y := by
  let W := 1 + norm6 u
  let box := Set.Icc (fun _ : Var n => -W) (fun _ => W)
  have eq : objective p t u = norm6 u := by simp [objective, hu]
  have mem (x : Var n → ℝ) (h : objective p t x ≤ norm6 u) : x ∈ box := by
    have h' (i : Var n) : |x i| ≤ W :=
      (bounded p t ht x i).trans (add_le_add_right h 1)
    exact ⟨fun i => (abs_le.mp (h' i)).1, fun i => (abs_le.mp (h' i)).2⟩
  have hc : Continuous (objective p t) := by
    unfold objective penalty norm6 res delta turn75 pt
    fun_prop
  have compact : IsCompact box := isCompact_Icc
  obtain ⟨x, _, hx⟩ := compact.exists_isMinOn ⟨u, mem u eq.le⟩ hc.continuousOn
  refine ⟨x, fun y => ?_⟩
  by_cases h : objective p t y ≤ norm6 u
  · exact hx (mem y h)
  · exact (hx (mem u eq.le)).trans (eq.le.trans (le_of_not_ge h))

private lemma stationary (p : Fin n → Pt75) (t : ℝ) (x : Var n → ℝ)
    (hx : ∀ y, objective p t x ≤ objective p t y) (i : Var n) (g : ℝ)
    (hd : HasDerivAt (fun z => penalty p (step i x z)) g 0) :
    x i ^ 5 + t * g = 0 := by
  have hl : IsLocalMin (fun z => objective p t (step i x z)) 0 := by
    apply Filter.Eventually.of_forall
    intro y
    simpa only [step_zero] using hx (step i x y)
  have h6 : HasDerivAt (fun z => norm6 (step i x z)) (6 * x i ^ 5) 0 := by
    have h : ∀ j ∈ (Finset.univ : Finset (Var n)), HasDerivAt
        (fun z => step i x z j ^ 6) (if j = i then 6 * x j ^ 5 else 0) 0 := by
      intro j _
      simpa [step_zero] using (step_deriv i x j).fun_pow 6
    simpa [norm6] using HasDerivAt.fun_sum h
  have hobj : HasDerivAt (fun z => objective p t (step i x z))
      (6 * t * g + 6 * x i ^ 5) 0 := (hd.const_mul (6*t)).add h6
  linarith [hl.hasDerivAt_eq_zero hobj]

private lemma coeff_bound (n : ℕ) :
    Fintype.card (Tri n) * 360 ≤ (n+10)^6 := by
  simp only [Tri, Fintype.card_prod, Fintype.card_fin]
  have h : n ^ 3 ≤ (n+10)^3 := Nat.pow_le_pow_left (by omega) _
  have h' : 360 ≤ (n+10)^3 :=
    Nat.le_trans (by decide : 360 ≤ 10^3) (Nat.pow_le_pow_left (by omega) 3)
  calc
    _ = n^3 * 360 := by ring
    _ ≤ (n+10)^3 * (n+10)^3 := Nat.mul_le_mul h h'
    _ = _ := by ring

theorem optimize (p : Fin n → Pt75) (hp : general75 p) :
    ∃ (W : ℝ) (τ : Type) (s : Var n → Finset τ)
      (coeff : Var n → τ → ℤ) (expo : Var n → τ → Var n → ℕ),
      (∀ i u, u ∈ s i → ∑ k, expo i u k ≤ 3) ∧
      (∀ i, ∑ u ∈ s i, (coeff i u).natAbs ≤ (n+10)^6) ∧
      ∀ t : ℝ, W < t → ∃ x : Var n → ℝ,
        (∀ i, |x i| ≤ W) ∧
        (∀ i j k, i ≠ j → i ≠ k → j ≠ k →
          1/2 ≤ (sign p i j k : ℝ) * turn75 (pt x i) (pt x j) (pt x k)) ∧
        ∀ i, x i ^ 5 + t * (∑ u ∈ s i, (coeff i u : ℝ) * ∏ k, x k ^ expo i u k) = 0 := by
  obtain ⟨u, hu⟩ := feasible p hp
  obtain ⟨g, ⟨τ, ft, c, e, hd, hc, he⟩, hg⟩ := gradient p
  refine ⟨1 + norm6 u, τ, fun _ => Finset.univ, c, e, fun i a _ => hd i a,
    fun i => (hc i).trans (coeff_bound n), ?_⟩
  intro t ht
  have hpos : 0 < t := by linarith [norm6_nonneg u]
  obtain ⟨x, hx⟩ := global_min p u hu t hpos
  have hb := hx u
  rw [show objective p t u = norm6 u by simp [objective, hu]] at hb
  refine ⟨x, fun i => (bounded p t hpos x i).trans (by linarith), ?_, ?_⟩
  · intro i j k hij hik hjk
    let a : Tri n := (i,j,k)
    have ha : good a := ⟨hij,hik,hjk⟩
    have hs : res p a x ^ 2 ≤ penalty p x :=
      Finset.single_le_sum (f := fun b => res p b x ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
    have hsmall : penalty p x < 1/4 := by
      by_contra! hlarge
      unfold objective at hb
      nlinarith [norm6_nonneg x, mul_nonneg hpos.le (sub_nonneg.mpr hlarge)]
    have hres : -(1/2) ≤ res p a x := by
      nlinarith [sq_nonneg (res p a x + 1/2)]
    rw [res, sg, req, ite_eq_left ha, ite_eq_left ha, Int.cast_one] at hres
    change -(1/2) ≤ (sign p i j k : ℝ) * turn75 (pt x i) (pt x j) (pt x k) -
      1 - x (.inr a) * x (.inr a) at hres
    nlinarith [sq_nonneg (x (.inr a))]
  · intro i
    rw [← he i x]
    exact stationary p t x hx i _ (hg i x)

end GridOpt
end
