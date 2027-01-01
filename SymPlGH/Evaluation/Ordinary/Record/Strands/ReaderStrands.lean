module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.ReaderAtoms
public import SymPlGH.Evaluation.Ordinary.Record.Strands.ClosedStrandData
public import SymPlGH.Evaluation.Ordinary.Record.Strands.OrdinaryParts
public import SymPlGH.Evaluation.Ordinary.Record.Strands.FibreCompiled
public import SymPlGH.Evaluation.Ordinary.Record.Strands.TemplateRecord
public import SymPlGH.Evaluation.Ordinary.Record.Strands.CompiledCouponParity
public import SymPlGH.Evaluation.Ordinary.Record.Strands.FrameRecord
public import SymPlGH.Evaluation.Ordinary.Record.Strands.FibreLaw

/-!
# The frame relation of the readers of the strand data

See Theorem 17.23.

The reader of a sort letter `x` at the `t`-th tag of the tuples `zz` is, over the closed slot tables,
the program of one graded letter per strand at the transition of its tag, with the matrices
`fr (reader x j)` (`readerAtom_kernel`). Its law keeps the end labels and admits the paths stepping
by the transition of the tag (`fibreLaw_reader_ends`, `fibreLaw_reader_adm`). So the frame relation
(E) of the reader atom in the graded frames follows from the form of the block of the reader in
matrix-unit coordinates (`readerE_strands`): it preserves the grades and is, on the coordinates of the
grade of the tag, the tensor product of the matrices `fr (reader x j)` read in `ℂ`, and zero on the
other grades. The matrices of a reader at any transition are `readerMatsAt`; at the transition of its tag they are
`readerMats` (`readerMats_eq_at`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp
open Matrix

section Map

variable {G : Type} [DecidableEq G] {n sd : ℕ} (crd : G × Fin n ↪ Fin sd) {K : Type} [CommRing K] (κ : K →+* ℂ)

/-- The image of a graded move letter under the field map. -/
theorem gradedL_moveL_map (g' g : G) (A : Matrix (Fin n) (Fin n) K) (y x : Fin sd) :
    κ (gradedL crd (moveL g' g A) y x) = gradedL crd (moveL g' g (A.map κ)) y x := by
  simp only [gradedL, Matrix.of_apply]
  rcases dec crd y with _ | ⟨h', i'⟩ <;> rcases dec crd x with _ | ⟨h, i⟩
  · simp
  · simp
  · simp
  · simp only [moveL]
    split_ifs <;> simp

end Map

variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  (lineR : LineLetter N → G) {n sd : ℕ} [NeZero sd] (crd : G × Fin n ↪ Fin sd) {D : ℕ}
  [NeZero D] (tagTr : Fin D → G) (trs : SlotKey N → Config D → G × G × G)
  (fr : Slot N T.letters T.signature.coupons → Fin D → Fin D → Fin D → Matrix (Fin n) (Fin n) Lp.K)
  (frR : Slot N T.letters T.signature.coupons → Fin D → G → Matrix (Fin n) (Fin n) Lp.K)
  (frSh : Slot N T.letters T.signature.coupons → Config D → ZMod 2)
  (plainM : Slot N T.letters T.signature.coupons → Matrix (Fin sd) (Fin sd) Lp.K) (σc : Lp.K →+* Lp.K)
  (par : Fin sd → ZMod 2)

/-- The letters of the reader of `x` at a configuration, strand by strand. -/
abbrev readerSlotLetters (x : Fin T.letters) (τ : Config D) (j : ℕ) : Matrix (Fin sd) (Fin sd) Lp.K :=
  readerL crd fun h => frR (.reader x ⟨j % 4, Nat.mod_lt _ (by norm_num)⟩) τ.1 h

/-- **The kernel of a reader of the closed strand data** is the program of its letters, one per
strand. -/
theorem readerAtom_kernel (x : Fin T.letters) (τ : Config D)
    (y : WordIdx (strandDim (d := sd) (sOf ρ)) ((withReaders T.signature).output (Fin.natAdd T.signature.coupons x)))
    (x' : WordIdx (strandDim (d := sd) (sOf ρ)) ((withReaders T.signature).input (Fin.natAdd T.signature.coupons x))) :
    matWithReaders (sOf ρ) (couponLC ρ roleOf (D := D)) (readerLC ρ (D := D))
        (strandTabC crd trs fr frR frSh plainM σc) (strandTabOfC crd trs fr frR frSh plainM σc)
          par τ
        (Fin.natAdd T.signature.coupons x) y x' =
      kern par ((List.range (sOf ρ x)).map fun j => Move.mat j (readerSlotLetters crd frR x τ j))
        (toListS (sOf ρ) _ y) (toListS (sOf ρ) _ x') := by
  have e := matWithReaders_mapEntry (closeLetter (c := 1)) (closedKind (R := slotCount N T.letters T.signature.coupons)
      false false) (strandTab crd trs fr frR frSh plainM) (strandTabOf crd trs fr frR frSh plainM)
    (strandTabC crd trs fr frR frSh plainM σc) (strandTabOfC crd trs fr frR frSh plainM σc)
    (strandTabC_close crd trs fr frR frSh plainM σc)
      (strandTabOfC_close crd trs fr frR frSh plainM σc)
    (sOf ρ) (couponLS ρ roleOf) (readerLS ρ) par
  have e' := congrFun (congrFun (congrFun (congrFun e τ) (Fin.natAdd T.signature.coupons x)) y) x'
  refine e'.trans ?_
  unfold matWithReaders
  rw [progAt_withReaders_reader, List.map_map]
  congr 1
  exact readerLS_moves ρ crd trs fr frR frSh plainM x τ

/-- The matrices of the reader of `x` at a configuration, read in `ℂ`. -/
abbrev readerMats (κ : Lp.K →+* ℂ) (x : Fin T.letters) (τ : Config D) (t : Fin (sOf ρ x)) : Matrix (Fin n) (Fin n) ℂ :=
  (frR (.reader x ⟨t.val % 4, Nat.mod_lt _ (by norm_num)⟩) τ.1 (tagTr τ.1)).map κ

/-- The matrices of the reader of `x` at a configuration and a transition `h`, read in `ℂ` (Lemma 17.27: on a typed
`X` the reader acts at the transition of the coordinates of the frame). -/
abbrev readerMatsAt (κ : Lp.K →+* ℂ) (x : Fin T.letters) (τ : Config D) (h : G) (t : Fin (sOf ρ x)) :
    Matrix (Fin n) (Fin n) ℂ :=
  (frR (.reader x ⟨t.val % 4, Nat.mod_lt _ (by norm_num)⟩) τ.1 h).map κ

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
