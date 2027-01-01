module

public import SymPlGH.Paper.Section14PlusDiscFamilyEntMarks
public import SymPlGH.Paper.Section14PlusDiscFamilyRotIncl

/-! The current at the source of each inclusion of a rotated side. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Paper.Section14Composite

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {ws : WordProgram}
    {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature}
    {cands : Bool → List Letter} {r : Record}
    {D : List (ℕ × Bool)} {sp : RotSide P} {oR oL : Option (RotSide P)}
    {ss : List (Option (RotSide P) × Option (RotSide P))}
    {i tR tL j k ji ja : ℕ}

/-- A present side has the bank current at its adjoint and the transported current at its inclusion. -/
theorem ent_side_spec {uS uT : Word}
    (htr : ∀ L M, Cat.trF ws L M = Cat.trW (Cat.pws ws L) M)
    (hs : SideSpec Cat ws leg K i ji ja (Cat.pws ws D) uS uT (some sp)) :
    Cat.bank (sideCur sp) ∧ sp.incl.src = [(Cat.trF ws D (sideCur sp), true)] ∧
      sp.adj.tgt = [(sideCur sp, true)] := by
  obtain ⟨a, b, N, x, y, -, -, -, -, ha, hb, hN, hw, -, -, rfl⟩ := hs
  rw [htr]
  simp only [sideCur, hw, List.headD_cons, hN]
  exact ⟨hb, ha, trivial⟩

private theorem ent_seams_get {b n : ℕ}
    (hs : seamsOf Cat ws leg cands i oR oL D b n = some ss) {t : ℕ} (ht : t < n) :
    seamSide Cat ws leg cands i 0 3 (b+t) D oR = some (ss.getD t (none,none)).1 ∧
    seamSide Cat ws leg cands i 1 2 (b+t) D oL = some (ss.getD t (none,none)).2 := by
  induction n generalizing b t ss with
  | zero => omega
  | succ n ih =>
    simp only [seamsOf, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hs
    obtain ⟨sR, hR, sL, hL, rest, hr, rfl⟩ := hs
    cases t with
    | zero => exact ⟨hR, hL⟩
    | succ t =>
      rw [show b + (t + 1) = (b + 1) + t by omega]
      exact ih hr (Nat.lt_of_succ_lt_succ ht)

set_option quotPrecheck false
set_option hygiene false
local notation "𝐥" => Record.discLeg Cat K r

private theorem ent_seam_incl (he : r.exprs[i]? = some (.rotMap tR tL j k))
    {m : ℕ} {o : Option (RotSide P)} (hj : ji < 2)
    (hs : seamSide Cat r.program 𝐥 cands i ji ja m D (some sp) = some o) :
    ∃ sp', o = some sp' ∧ RotInclForm Cat r.program sp' ∧
      sp'.incl.src = [(Cat.trF r.program (D.drop m) (sideCur sp), true)] := by
  simp only [seamSide, Option.map_eq_some_iff] at hs
  obtain ⟨p, hp, rfl⟩ := hs
  simp only [seamAt, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hp
  obtain ⟨c, hc, a, -, x, hx, rfl⟩ := hp
  have hw := (seamWire_spec Cat hc).1.1
  rw [PlusCatalogue.occAt, Option.map_eq_some_iff] at hx
  obtain ⟨k', -, rfl⟩ := hx
  refine ⟨_, rfl, ⟨_, k', hw, ?_⟩, hw⟩
  simp only [hw, PlusCatalogue.wrapOcc, PlusCatalogue.readsAt, colourPair, List.length_singleton,
    discLeg_rotMap_incl Cat K he hj]
  rw [discLeg_rotMap_other Cat K he (jj := ji) (o := 1) (by omega),
      discLeg_rotMap_other Cat K he (jj := ji) (o := 1+1) (by omega)]

/-- The right inclusion at an interior cut reads the current transported over the suffix. -/
theorem ent_seam_spec_R (he : r.exprs[i]? = some (.rotMap tR tL j k))
    (hseams : seamsOf Cat r.program 𝐥 cands i oR oL D 1 (D.length - 1) = some ss)
    {m : ℕ} (hm : 0 < m) (hlt : m < D.length) (ho : oR = some sp) :
    ∃ sp', (ss.getD (m-1) (none,none)).1 = some sp' ∧ RotInclForm Cat r.program sp' ∧
      sp'.incl.src = [(Cat.trF r.program (D.drop m) (sideCur sp), true)] := by
  have hs := (ent_seams_get hseams (t := m - 1) (by omega)).1
  rw [show 1 + (m - 1) = m by omega, ho] at hs
  exact ent_seam_incl he (by decide) hs

/-- The left inclusion at an interior cut reads the current transported over the suffix. -/
theorem ent_seam_spec_L (he : r.exprs[i]? = some (.rotMap tR tL j k))
    (hseams : seamsOf Cat r.program 𝐥 cands i oR oL D 1 (D.length - 1) = some ss)
    {m : ℕ} (hm : 0 < m) (hlt : m < D.length) (ho : oL = some sp) :
    ∃ sp', (ss.getD (m-1) (none,none)).2 = some sp' ∧ RotInclForm Cat r.program sp' ∧
      sp'.incl.src = [(Cat.trF r.program (D.drop m) (sideCur sp), true)] := by
  have hs := (ent_seams_get hseams (t := m - 1) (by omega)).2
  rw [show 1 + (m - 1) = m by omega, ho] at hs
  exact ent_seam_incl he (by decide) hs


end SymPlGH.Paper.Section14Record
