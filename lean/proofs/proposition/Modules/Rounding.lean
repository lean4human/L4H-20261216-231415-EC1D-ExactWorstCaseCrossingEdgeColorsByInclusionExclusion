import Target
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

def Bound75 (n : ℕ) (p : Fin n → Pt75) : Prop :=
  let r : ℕ := 2 ^ (2 ^ ((n + 10) ^ 8))
  ∃ q : Fin n → Pt75, (∀ i, |(q i).1| ≤ (r : ℝ) ∧ |(q i).2| ≤ (r : ℝ)) ∧
    ∀ i j k, i ≠ j → i ≠ k → j ≠ k → 0 < turn75 (p i) (p j) (p k) →
      (1 : ℝ) / 2 ≤ turn75 (q i) (q j) (q k)

namespace Rounding75

def scale (r : ℕ) : ℝ := 32 * (r + (1 : ℝ))

lemma scalePos (r : ℕ) : 0 < scale r := by
  unfold scale
  positivity

noncomputable def digit (r : ℕ) (x : ℝ) := ⌊scale r * (x + r)⌋₊

lemma digit_spec {r : ℕ} {x : ℝ} (h : |x| ≤ (r : ℝ)) :
    (digit r x : ℝ) ≤ scale r * (x+r) ∧
    scale r * (x+r) < (digit r x : ℝ) + 1 := by
  exact ⟨Nat.floor_le (mul_nonneg (scalePos r).le (by linarith [(abs_le.mp h).1])),
    Nat.lt_floor_add_one _⟩

lemma digit_lt {r : ℕ} {x : ℝ} (h : |x| ≤ (r : ℝ)) :
    digit r x < 1024 * (r+1)^2 := by
  have h1 := (digit_spec h).1
  have h2 := mul_le_mul_of_nonneg_left (abs_le.mp h).2 (scalePos r).le
  have h3 : (digit r x : ℝ) < 1024 * ((r:ℝ)+1)^2 := by
    unfold scale at h1 h2
    linarith [Nat.cast_nonneg (α:=ℝ) r, sq_nonneg (r:ℝ)]
  exact_mod_cast h3

lemma err {r : ℕ} {x y : ℝ} (hx : |x| ≤ (r:ℝ)) (hy : |y| ≤ (r:ℝ)) :
    |(digit r x : ℝ) - digit r y - scale r * (x-y)| ≤ 1 := by
  obtain ⟨a,b⟩ := digit_spec hx
  obtain ⟨c,d⟩ := digit_spec hy
  rw [abs_le]
  constructor <;> linarith

lemma diff {r : ℕ} {x y : ℝ} (hx : |x| ≤ (r:ℝ)) (hy : |y| ≤ (r:ℝ)) :
    |scale r * (x-y)| ≤ 2*r*scale r := by
  rw [abs_mul,abs_of_pos (scalePos r),mul_comm (2*(r:ℝ))]
  exact mul_le_mul_of_nonneg_left ((abs_sub x y).trans (by linarith)) (scalePos r).le

lemma prod_err_aux {x y a b c : ℝ} (h : |x| ≤ c) (k : |y| ≤ c)
    (ha : |a-x| ≤ 1) (hb : |b-y| ≤ 1) : |a*b-x*y| ≤ 2*c+1 := by
  have bb : |b| ≤ 1+c := by
    have e := abs_add_le (b-y) y
    rw [sub_add_cancel] at e
    linarith
  rw [show a*b-x*y = (a-x)*b + x*(b-y) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  have v := mul_le_mul_of_nonneg_right ha (abs_nonneg b)
  have w := mul_le_mul_of_nonneg_left hb (abs_nonneg x)
  linarith

lemma prod_err {r : ℕ} {x y z w : ℝ} (hx : |x| ≤ (r:ℝ)) (hy : |y| ≤ (r:ℝ))
    (hz : |z| ≤ (r:ℝ)) (hw : |w| ≤ (r:ℝ)) :
    |((digit r x : ℝ) - digit r y) * ((digit r z : ℝ) - digit r w) -
      scale r * (x-y) * (scale r * (z-w))| ≤ 2*(2*r*scale r)+1 :=
  prod_err_aux (diff hx hy) (diff hz hw) (err hx hy) (err hz hw)

lemma margin (r : ℕ) : 2 * (2 * (2*r*scale r) + 1) < (scale r)^2 * (1/2) := by
  unfold scale
  linarith [Nat.cast_nonneg (α:=ℝ) r, sq_nonneg (r:ℝ)]

def InBox (r : ℕ) (a : Pt75) : Prop :=
  |a.1| ≤ (r:ℝ) ∧ |a.2| ≤ (r:ℝ)

noncomputable def locate {r : ℕ} (a : Pt75) (ha : InBox r a) : Cell75 (1024 * (r+1)^2) :=
  (⟨digit r a.1, digit_lt ha.1⟩,⟨digit r a.2, digit_lt ha.2⟩)

lemma rounded_pos {r : ℕ} {a b c : Pt75} (ha : InBox r a) (hb : InBox r b)
    (hc : InBox r c) (h : 1/2 ≤ turn75 a b c) :
    0 < gridTurn75 (locate a ha) (locate b hb) (locate c hc) := by
  have u := (abs_le.mp (prod_err hb.1 ha.1 hc.2 ha.2)).1
  have v := (abs_le.mp (prod_err hb.2 ha.2 hc.1 ha.1)).2
  have w := mul_le_mul_of_nonneg_left h (sq_nonneg (scale r))
  unfold turn75 at w
  apply Int.cast_pos (R:=ℝ) |>.mp
  simp only [gridTurn75, locate]
  push_cast
  linarith only [u,v,w,margin r]

lemma flip (a b c : Pt75) : turn75 b a c = -turn75 a b c := by
  unfold turn75
  ring

lemma flip_grid {m : ℕ} (a b c : Cell75 m) :
    gridTurn75 b a c = -gridTurn75 a b c := by
  unfold gridTurn75
  ring

lemma line (a b c d : Pt75) (u v : ℝ) (h : u + v = 1) :
    turn75 a b (u • c + v • d) = u * turn75 a b c + v * turn75 a b d := by
  have e : v = 1-u := by linarith
  rw [e]
  simp only [turn75, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

lemma opp {u v x y : ℝ} (hu : 0 < u) (hv : 0 < v) (he : u*x+v*y=0)
    (hn : ¬ (x=0 ∧ y=0)) : (0 < x ∧ y < 0) ∨ (x < 0 ∧ 0 < y) := by
  rcases lt_trichotomy x 0 with hx|hx|hx
  · right
    refine ⟨hx,lt_of_not_ge fun hy => ?_⟩
    linarith [mul_neg_of_pos_of_neg hu hx,mul_nonpos_of_nonneg_of_nonpos hv.le hy]
  · subst x
    simp [hv.ne'] at he
    exact (hn ⟨rfl,he⟩).elim
  · left
    refine ⟨hx,lt_of_not_ge fun hy => ?_⟩
    linarith [mul_pos hu hx,mul_nonneg hv.le hy]

lemma turn_zero_index {n : ℕ} {p : Fin n → Pt75} (hg : general75 p)
    (e : Edge75 n) (k : Fin n) :
    turn75 (p e.val.1) (p e.val.2) (p k) = 0 → k=e.val.1 ∨ k=e.val.2 := by
  intro h
  by_contra! hne
  exact hg.2 _ _ _ e.property.ne hne.1.symm hne.2.symm h

lemma separates {n : ℕ} {p : Fin n → Pt75} (hg : general75 p) (e f : Edge75 n)
    (h : crosses75 p e f) :
    let a := p e.val.1
    let b := p e.val.2
    let c := p f.val.1
    let d := p f.val.2
    (0 < turn75 a b c ∧ turn75 a b d < 0) ∨
    (turn75 a b c < 0 ∧ 0 < turn75 a b d) := by
  obtain ⟨hne,x,xe,xf⟩ := h
  obtain ⟨u,v,_,_,hu,ex⟩ := xe
  obtain ⟨s,t,hs,ht,hw,ey⟩ := xf
  have hz : turn75 (p e.val.1) (p e.val.2) x = 0 := by
    rw [← ex,line _ _ _ _ u v hu]
    unfold turn75
    ring
  rw [← ey,line _ _ _ _ s t hw] at hz
  apply opp hs ht hz
  rintro ⟨hc,hd⟩
  have h1 := turn_zero_index hg e _ hc
  have h2 := turn_zero_index hg e _ hd
  have e1 := e.property
  have e2 := f.property
  apply hne
  apply Subtype.ext
  exact Prod.ext (by omega) (by omega)

lemma distinct {n : ℕ} {p : Fin n → Pt75} {i j k : Fin n}
    (h : turn75 (p i) (p j) (p k) ≠ 0) : i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  refine ⟨?_,?_,?_⟩
  · rintro rfl
    exact h (by unfold turn75; ring)
  · rintro rfl
    exact h (by unfold turn75; ring)
  · rintro rfl
    exact h (by unfold turn75; ring)

def Keeps {n b : ℕ} (p : Fin n → Pt75) (g : Fin n → Cell75 b) : Prop :=
  ∀ i j k, 0 < turn75 (p i) (p j) (p k) → 0 < gridTurn75 (g i) (g j) (g k)

lemma Keeps.neg {n b : ℕ} {p : Fin n → Pt75} {g : Fin n → Cell75 b} (h : Keeps p g)
    {i j k : Fin n} (ht : turn75 (p i) (p j) (p k) < 0) :
    gridTurn75 (g i) (g j) (g k) < 0 := by
  have e := h j i k (by rw [flip]; exact neg_pos.mpr ht)
  rw [flip_grid] at e
  exact neg_pos.mp e

lemma Keeps.separates {n b : ℕ} {p : Fin n → Pt75} {g : Fin n → Cell75 b} (h : Keeps p g)
    (hg : general75 p) (e f : Edge75 n) (hc : crosses75 p e f) :
    gridTurn75 (g e.val.1) (g e.val.2) (g f.val.1) *
    gridTurn75 (g e.val.1) (g e.val.2) (g f.val.2) < 0 := by
  rcases Rounding75.separates hg e f hc with ⟨s,t⟩|⟨s,t⟩
  · exact mul_neg_of_pos_of_neg (h _ _ _ s) (h.neg t)
  · exact mul_neg_of_neg_of_pos (h.neg s) (h _ _ _ t)

lemma Keeps.crosses {n b : ℕ} {p : Fin n → Pt75} {g : Fin n → Cell75 b} (h : Keeps p g)
    (hg : general75 p) (e f : Edge75 n) (hc : crosses75 p e f) :
    gridCross75 g e f = true := by
  have hr : crosses75 p f e := ⟨hc.1.symm, by rw [Set.inter_comm]; exact hc.2⟩
  have h1 : turn75 (p e.val.1) (p e.val.2) (p f.val.1) ≠ 0 ∧
            turn75 (p e.val.1) (p e.val.2) (p f.val.2) ≠ 0 := by
    rcases Rounding75.separates hg e f hc with ⟨s,t⟩|⟨s,t⟩
    · exact ⟨s.ne',t.ne⟩
    · exact ⟨s.ne,t.ne'⟩
  obtain ⟨_,u,v⟩ := distinct h1.1
  obtain ⟨_,w,z⟩ := distinct h1.2
  exact decide_eq_true ⟨u,w,v,z,h.separates hg e f hc,h.separates hg f e hr⟩

lemma Keeps.general {n b : ℕ} {p : Fin n → Pt75} {g : Fin n → Cell75 b} (h : Keeps p g)
    (hn : 3 ≤ n) (hg : general75 p) : gridGeneral75 g = true := by
  have nonzero : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → gridTurn75 (g i) (g j) (g k) ≠ 0 := by
    intro i j k hij hik hjk
    rcases lt_or_gt_of_ne (hg.2 i j k hij hik hjk) with l|r
    · exact (h.neg l).ne
    · exact (h i j k r).ne'
  unfold gridGeneral75
  apply decide_eq_true
  refine ⟨?_,nonzero⟩
  intro i j hij he
  have ex : ∃ k : Fin n, i ≠ k ∧ j ≠ k := by
    have cases : (i.val ≠ 0 ∧ j.val ≠ 0) ∨ (i.val ≠ 1 ∧ j.val ≠ 1) ∨
        (i.val ≠ 2 ∧ j.val ≠ 2) := by omega
    rcases cases with h0 | h1 | h2
    · exact ⟨⟨0,by omega⟩,fun e => h0.1 (congrArg Fin.val e),fun e => h0.2 (congrArg Fin.val e)⟩
    · exact ⟨⟨1,by omega⟩,fun e => h1.1 (congrArg Fin.val e),fun e => h1.2 (congrArg Fin.val e)⟩
    · exact ⟨⟨2,by omega⟩,fun e => h2.1 (congrArg Fin.val e),fun e => h2.2 (congrArg Fin.val e)⟩
  obtain ⟨k,hik,hjk⟩ := ex
  apply nonzero i j k hij hik hjk
  simp [he,gridTurn75]

end Rounding75

theorem rounding75 {n : ℕ} (hn : 3 ≤ n) (p : Fin n → Pt75)
    (hg : general75 p) (hb : Bound75 n p) :
    ∃ g : Fin n → Cell75 (side75 n), gridGeneral75 g = true ∧
      ∀ e f, crosses75 p e f → gridCross75 g e f = true := by
  let r : ℕ := 2 ^ (2 ^ ((n + 10) ^ 8))
  obtain ⟨q,hq,hm⟩ := hb
  have eq : side75 n = 1024 * (r+1)^2 := by
    rw [side75,ite_eq_right (show ¬ n ≤ 2 by omega)]
  rw [eq]
  let g := fun i => Rounding75.locate (r:=r) (q i) (hq i)
  have keep : Rounding75.Keeps p g := by
    intro i j k h
    obtain ⟨u,v,w⟩ := Rounding75.distinct h.ne'
    exact Rounding75.rounded_pos (hq i) (hq j) (hq k) (hm i j k u v w h)
  exact ⟨g,keep.general hn hg,keep.crosses hg⟩
