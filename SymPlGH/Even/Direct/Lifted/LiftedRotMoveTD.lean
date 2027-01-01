module

public import SymPlGH.Even.Direct.Lifted.LiftedElimMoveTD
public import SymPlGH.Even.Direct.Lifted.LiftedLeavesOcc
public import SymPlGH.Even.Direct.Lifted.LiftedRouteReads
public import SymPlGH.Even.Direct.Lifted.LiftedElimReads

/-!
# The move law of the rotation at the admissible values of the typed datum

Lemma 14.23, read at the typed datum (Lemma 14.34). At the
admissible values of the typed datum (`AdmTD`) every occurrence leaf carries the twist of its occurrence at its lift,
and at the reading of the variables (`VarReadsL` of `VarReadTD`) its label is the code of its left part. So the leaves
of a node are those of its top label at every right lift (`leavesL_td`), and when the permutations of the words of the
node compose its root is its top label followed by its twist (`rootTerm_eval_td`). This is the root law of the move of
the rotation at the typed datum (`rotMoveL_tdV`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation}

section RootTD

variable {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {lo : Letter → Fin R₀.letters} {tl : Letter → H → Letter}
  {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  {d : ℕ} (code : RT.Perms ↪ Fin d) {inProgram outP : CExpr R₀.signature → H} {X : CompressedExpansion R₀.signature}
  {ws : WordProgram} (ν : ℕ → H)

local notation "𝕄" => RT.Perms ⋊[actHom hτ.act hτ.mul] H

/-- **The leaves of a node at the typed datum are those of its top label** at a right lift, at an admissible value
read by the reading of the variables. -/
theorem leavesL_td (hin : ∀ c, inProgram c = wordPerm T.σ (inLettersC X ws c))
    (hout : ∀ c, outP c = wordPerm T.σ (outLettersC X ws c)) {ρ : H} {leaf fr : ℕ → 𝕄} {c : CExpr R₀.signature}
    {y : List (Fin d)} (hR : VarReadsL outP (VarReadTD hτ code) ρ leaf c y) (hA : AdmTD hτ outP ν ρ c leaf fr) :
    LeavesL (actHom hτ.act hτ.mul) code inProgram outP leaf c 0 y ρ := by
  refine leavesL_of_parts (actHom hτ.act hτ.mul) code inProgram outP leaf c y ρ (fun i k ρ' hi => ?_) (fun i k ρ' hi => ?_)
  · have hk : (CExpr.varKinds c)[i]? = some none :=
      (CExpr.occLifts_isSome outP ρ c i _ hi).mpr rfl
    have hil : i < nVars c := (List.getElem?_eq_some_iff.mp hk).1
    have hl : (varLiftsL outP ρ c)[i]? = some ((varLiftsL outP ρ c)[i]'(by rw [length_varLiftsL]; exact hil)) :=
      List.getElem?_eq_getElem _
    have hy : y[i]? = some (y[i]'(by rw [hR.1]; exact hil)) := List.getElem?_eq_getElem _
    have hv := hR.2 i none _ _ hk hl hy
    simp only [VarReadTD] at hv
    rw [hy, hv]
    simp [Expr.decodePerm_code]
  · have hil : i < nVars c := by
      have := (List.getElem?_eq_some_iff.mp hi).1
      rwa [CExpr.length_occLifts] at this
    have ht := hA.1 i hil
    rw [ht, List.getD_eq_getElem?_getD, hi]
    simp only [Option.getD_some, varTwist, hin, hout]
    rfl

/-- **The root of a node at the typed datum is its top label followed by its twist** (Lemma 14.34), at an
admissible value read by the reading of the variables, when the permutations of its words compose. -/
theorem rootTerm_eval_td (hin : ∀ c, inProgram c = wordPerm T.σ (inLettersC X ws c))
    (hout : ∀ c, outP c = wordPerm T.σ (outLettersC X ws c)) {ρ : H} {leaf fr : ℕ → 𝕄} {c : CExpr R₀.signature}
    {y : List (Fin d)} (hR : VarReadsL outP (VarReadTD hτ code) ρ leaf c y) (hP : PermsL inProgram outP c)
    (hA : AdmTD hτ outP ν ρ c leaf fr) :
    (rootTerm c 0).eval leaf fr = SemidirectProduct.inl (topCL code act inProgram outP c y ρ) *
      SemidirectProduct.inr (permTwist (inProgram c) (outP c) ρ) :=
  eval_rootTerm_lifted (actHom hτ.act hτ.mul) code inProgram outP leaf fr c 0 y ρ hP
    (leavesL_td hτ code ν hin hout hR hA)

variable {DT : DecoReading RT} {P : DecoProgram} {segs : ℕ → List (ℕ × Bool)} {addr : ℕ → ℕ}

/-- **The move law of the rotation at the admissible values of the typed datum** (Lemmas 14.23 and 14.34): with
the members read by `tdMemberReading`, the ports read from the left lifts of their words, the variables read by
`VarReadTD` and the admissible values `AdmTD`, the first half of the cap is the first half of the cup moved by the top
label (`RotMoveL`). -/
theorem rotMoveL_tdV [RT.PrincipalReaders] (pv : ℕ → 𝕄) (hlo : ∀ (a : Letter) (l : H), DT.lo (tl a l) = T.lo l (lo a))
    (hst : ∀ (lab : ℕ × ℕ) (a : Fin R₀.letters) (l l' : H),
      ((DT.start lab (T.lo l a) : ℕ) = DT.start lab (T.lo l' a)))
    (hin : ∀ c, inProgram c = wordPerm T.σ (inLettersC X ws c))
    (hout : ∀ c, outP c = wordPerm T.σ (outLettersC X ws c))
    (HL : RunLettersL T X ws P (tdMemberReading T lo tl hreaders DT hτ.act hτ.mul pv) outP
      (fun (lam : H) (q : ℕ × Bool) => (permLift (portPermL outP addr q) lam : H)) segs addr) :
    RotMoveL T code act inProgram outP X ws P (tdMemberReading T lo tl hreaders DT hτ.act hτ.mul pv) (AdmTD hτ outP ν)
      (fun (lam : H) (q : ℕ × Bool) => (permLift (portPermL outP addr q) lam : H)) segs addr
      (VarReadsL outP (VarReadTD hτ code)) :=
  rotMoveL_td hτ code pv hlo hst hin hout HL fun _ _ _ _ _ hR _ hP hA => rootTerm_eval_td hτ code ν hin hout hR hP hA

end RootTD

end SymPlGH.Record.Direct
