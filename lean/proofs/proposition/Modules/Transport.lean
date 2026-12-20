import Palette
import Crossing
import Rounding

/- The finite counting theorem and the grid-to-real comparison are due to
   ElonSG, Lean4Human EC1D, issue 2, comment 7807353550 (2026-12-21 access).
   The grid witness only needs to preserve crossings in one direction. -/

theorem smallGrid75 {n : ℕ} (hn : n ≤ 2) (p : Fin n → Pt75) :
    ∃ g : Fin n → Cell75 (side75 n), gridGeneral75 g = true ∧
      ∀ e f, crosses75 p e f → gridCross75 g e f = true := by
  have side : side75 n = 2 := by rw [side75, ite_eq_left hn]
  rw [side]
  let g : Fin n → Cell75 2 := fun i => (Fin.castLE hn i, 0)
  refine ⟨g, ?_, ?_⟩
  · unfold gridGeneral75
    apply decide_eq_true
    constructor
    · intro i j hij he
      exact hij (Fin.ext (congrArg (fun x : Cell75 2 => x.1.val) he))
    · intro i j k hij hik hjk
      have hi := i.isLt
      have hj := j.isLt
      have hk := k.isLt
      omega
  · intro e f h
    have he := e.property
    have hf := f.property
    exact (h.1 (Subtype.ext (Prod.ext (by omega) (by omega)))).elim

theorem target_of_bound75
    (bound : ∀ {n : ℕ}, 3 ≤ n → ∀ p : Fin n → Pt75, general75 p → Bound75 n p) :
    ∀ n : ℕ, enough75 n (count75 n) ∧ ∀ k : ℕ, enough75 n k → count75 n ≤ k := by
  intro n
  constructor
  case right =>
    intro k h
    apply (Palette.threshold n k).mp
    intro g hg
    obtain ⟨c,hc⟩ := h (Crossing.lift ∘ g) (Crossing.general g hg)
    exact ⟨c,fun e f hcross => hc e f (Crossing.meet g hcross)⟩
  intro p hp
  have witness : ∃ g : Fin n → Cell75 (side75 n), gridGeneral75 g = true ∧
      ∀ e f, crosses75 p e f → gridCross75 g e f = true := by
    rcases le_or_gt n 2 with hn | hn
    · exact smallGrid75 hn p
    · exact rounding75 hn p hp (bound hn p hp)
  obtain ⟨g,hg,transfer⟩ := witness
  obtain ⟨color,valid⟩ := (Palette.threshold n (count75 n)).mpr le_rfl g hg
  exact ⟨color,fun e f crossed => valid e f (transfer e f crossed)⟩
