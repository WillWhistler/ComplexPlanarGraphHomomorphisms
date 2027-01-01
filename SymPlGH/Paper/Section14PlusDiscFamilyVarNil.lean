module

public import SymPlGH.Paper.Section14PlusDiscFamilyRotTops

/-! # A rotation without sides adds no variables before the child -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Paper.Section14Composite

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)
    {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {cands : Bool → List Letter}
    {i j k : ℕ} {ss : List (Option (RotSide P) × Option (RotSide P))} {ps : List (ℕ × Bool)}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐊" => plusKinds Cat ws
local notation "𝐅" δ:arg => flatten Cat ws (Disc.term 𝐊 δ)
local notation "𝐃" => Disc Letter (Section14Composite.Piece P)

private theorem rotSeams_nil (h : seamsOf Cat ws leg cands i none none ps j k = some ss) :
    ∀ e ∈ ss, e = (none,none) := by
  induction k generalizing j ss with
  | zero => simp [seamsOf] at h; simp [h]
  | succ k ih =>
    simp only [seamsOf, seamSide, Option.bind_some, Option.map_eq_some_iff] at h
    obtain ⟨s, hs, rfl⟩ := h
    simpa using ih hs

private theorem rotWraps_nil (a : 𝐃) (h : ∀ e ∈ ss, e = (none,none)) :
    (𝐅 (rotWraps' Cat ws none none ss ps a)).varKinds = (𝐅 a).varKinds := by
  have hq : ∀ q (b : 𝐃), (𝐅 (rotWrap Cat ws none none q b)).varKinds = (𝐅 b).varKinds := by
    intro q b
    simp only [rotWrap, Disc.term, flatten, CExpr.varKinds, rotChi, sideChi, plusKinds,
      varKinds_idPorts, varKinds_cupPorts, List.nil_append, List.append_nil]
  induction ps generalizing ss with
  | nil => rfl
  | cons p ps ih =>
    cases ps with
    | nil => exact hq p a
    | cons q qs =>
      rw [rotWraps', hq]
      cases ss with
      | nil => exact ih (ss := []) (by simp)
      | cons s ss =>
        have he := h s List.mem_cons_self
        subst s
        exact ih (fun e he => h e (List.mem_cons_of_mem _ he))

theorem rotTopLabels_noSides {RT : RecordDatum P.L} {d : ℕ} (code : RT.Perms ↪ Fin d)
    (a : 𝐃) (y : List (Fin d)) (v : ℕ) (h : seamsOf Cat ws leg cands i none none ps j k = some ss) :
    RotTopLabels code (𝐅 (rotMidDisc Cat ws none none ss ps a)).varKinds y v
      (nVars (𝐅 (rotMidDisc Cat ws none none ss ps a)) - nVars (𝐅 a)) := by
  have he : (𝐅 (rotMidDisc Cat ws none none ss ps a)).varKinds = (𝐅 a).varKinds :=
    rotWraps_nil Cat ws a (rotSeams_nil Cat ws h)
  simp only [nVars, he, Nat.sub_self]
  exact fun _ hj => (Nat.not_lt_zero _ hj).elim

end SymPlGH.Paper.Section14Record
