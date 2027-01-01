module

public import SymPlGH.Paper.Section14PlusDiscRotMoves
public import SymPlGH.Paper.Section14PlusDiscFamilyGroupTree
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandTopCLTree

/-!
# Top labels at a current in a rotation (Lemma 14.47)

A prefix of inclusions or adjoints has label one. At a wrap the port
identity on the left fixes the top label and the dual identity on the
right changes the right lift of the child.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record
open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms)
  (inProgram outP : CExpr R₀.signature → H)

/-- Read the label of a subexpression at its own variable segment. -/
abbrev rotTop (f : CExpr R₀.signature) (y : List (Fin d)) (v : ℕ) (l : H) :=
  topCL code act inProgram outP f ((y.drop v).take (nVars f)) l

set_option quotPrecheck false
set_option hygiene false
local notation "𝐭" => rotTop code act inProgram outP

variable {f g : CExpr R₀.signature} {y : List (Fin d)} {v : ℕ} {l : H}
  {code act inProgram outP} (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)

include hact

theorem rotTop_pref (hf : LabelsOne code f ((y.drop v).take (nVars f))) :
    𝐭 (.comp f g) y v l = 𝐭 g y (v+nVars f) l := by
  have hn : nVars (.comp f g) = nVars f + nVars g := by
    simp only [nVars, CExpr.varKinds, List.length_append]
  unfold rotTop
  rw [topCL, hn, List.take_take, min_eq_left (Nat.le_add_right _ _),
    topCL_eq_one_of_labelsOne hact _ _ _ hf, hact, mul_one, List.drop_take, List.drop_drop,
    Nat.add_sub_cancel_left]

theorem rotTop_tensL (hg : OccFree g = true) :
    𝐭 (.tensor f g) y v l = 𝐭 f y v (permLift (outP g) l) := by
  have hn : nVars (.tensor f g) = nVars f + nVars g := by
    simp only [nVars, CExpr.varKinds, List.length_append]
  unfold rotTop
  rw [topCL_tensor_free_right code act inProgram outP hact f g hg, hn, List.take_take,
    min_eq_left (Nat.le_add_right _ _)]

include hone

theorem rotTop_tensR (hf : OccFree f = true) (hio : inProgram f = outP f) :
    𝐭 (.tensor f g) y v l = 𝐭 g y (v+nVars f) l := by
  have hn : nVars (.tensor f g) = nVars f + nVars g := by
    simp only [nVars, CExpr.varKinds, List.length_append]
  unfold rotTop
  rw [topCL_tensor_free_left code act inProgram outP hone hact f g hf hio, hn, List.drop_take,
    List.drop_drop, Nat.add_sub_cancel_left]

theorem rotTop_post (hg : OccFree g = true) (ho : outP f = outP g) :
    𝐭 (.comp f g) y v l = 𝐭 f y v l := by
  have hn : nVars (.comp f g) = nVars f + nVars g := by
    simp only [nVars, CExpr.varKinds, List.length_append]
  unfold rotTop
  rw [topCL_comp_free_right code act inProgram outP hone hact f g hg ho, hn, List.take_take,
    min_eq_left (Nat.le_add_right _ _)]

omit hact hone in
theorem Occless.occFree {n : ℕ} {S : CouponSignature n} {e : CExpr S}
    (h : Occless e) : OccFree e = true := by
  induction e <;> simp only [Occless] at h <;> simp_all [OccFree]

omit hone in
theorem rotTop_free (hf : OccFree f = true) :
    𝐭 (.comp f g) y v l = 𝐭 g y (v+nVars f) l := by
  have hn : nVars (.comp f g) = nVars f + nVars g := by
    simp only [nVars, CExpr.varKinds, List.length_append]
  unfold rotTop
  rw [topCL_comp_free_left code act inProgram outP hact f g hf, hn, List.drop_take,
    List.drop_drop, Nat.add_sub_cancel_left]

variable {A B Q J P D : CExpr R₀.signature}

omit hone in
/-- A seam, inclusion or adjoint preceding a disc contributes no top label. -/
theorem rotTop_seam (hA : LabelsOne code A ((y.drop v).take (nVars A)))
    (h0 : OccFree D = true) (hD : outP D = 1) :
    𝐭 (.comp A (.tensor J D)) y v l = 𝐭 J y (v+nVars A) l := by
  rw [rotTop_pref hact hA, rotTop_tensL hact h0, hD]
  simp [permLift]

/-- At a wrap the child is read at the lift supplied by the right identity. -/
theorem rotTop_wrap (hA : OccFree A = true) (hB : OccFree B = true)
    (hQ : OccFree Q = true) (hP : OccFree P = true) (hio : inProgram Q = outP Q) :
    𝐭 (.comp A (.comp B (.tensor Q (.tensor J P)))) y v l =
      𝐭 J y (v+nVars A+nVars B+nVars Q) (permLift (outP P) l) := by
  rw [rotTop_free hact hA, rotTop_free hact hB, rotTop_tensR hact hone hQ hio, rotTop_tensL hact hP]

/-- The text counterpart, including the final pairing. -/
theorem rotTop_map (hA : Occless A) (hB : Occless B)
    (hQ : Occless Q) (hP : Occless P) (hD : Occless D)
    (hio : inProgram Q = outP Q) (hp : outP (.tensor Q (.tensor J P)) = outP D) :
    𝐭 (.comp A (.comp B (.comp (.tensor Q (.tensor J P)) D))) y v l =
      𝐭 J y (v+nVars A+nVars B+nVars Q) (permLift (outP P) l) := by
  rw [rotTop_free hact hA.occFree, rotTop_free hact hB.occFree,
    rotTop_post hact hone hD.occFree hp, rotTop_tensR hact hone hQ.occFree hio, rotTop_tensL hact hP.occFree]

end SymPlGH.Paper.Section14Record
