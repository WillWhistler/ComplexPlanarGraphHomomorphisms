module

public import SymPlGH.Evaluation.Odd.Record.LeafLitGens
public import SymPlGH.Evaluation.Odd.Record.LeafLitRecord
public import SymPlGH.Evaluation.Odd.Record.EncVecStates
public import SymPlGH.Evaluation.Odd.Record.OddRNatDatum

/-!
# The leaf literal states of the odd column form as states of the record of the odd replica (Section 44)

Section 44 (`V = V_{L,1}` and `V^∨ = V_{L,-1}` are the two carrier letters; the encodings `ι_{L,u} e_x = e_x^{⊗k}`,
`ι_{R,u} e_y = (U e_y)^{⊗k}`, `U = H/√q`), Theorem 43.4 (the leaf rows `σ_p = (1 ⊗ ι_Y p ι_X^*) cup`), Section 41 (the
synchronised power `H_λ = ⊗_i σ_{λ_i}(H)` on the digits of the colours), Theorem 15.22.

At an outcome `P` of the reduction of Section 44 described by a certificate `w` with cyclic datum `cc`, on the odd
replica (`oddReplicaFrame P`, digit exponents `λ = (1,1,1,3)` at the positions of the literal colours, `oddLam` at the
digits of its colours):

* `litIndex_eq_idx`: the row-major literal index of the coordinates of a record word is the row-major number of the
  list of their colours;
* `oddColour`: **the literal colours as colours of the replica**, position `i` as digit `3 - i`, so that the number of
  a colour of the replica is the number of its literal colour (`replicaNum`, position `0` most significant);
  `oddRepNum`: the decision numbers of the literal colours as colours of the replica;
* `oddReplica_block`: **the block of the replica reads the replicated edge** `∏_i (ζ^{cExp(a_i, b_i)})^{λ_i}`;
* `oddU`: the source of the replica scaled by `1/√q`, a palette map `V_{R,-1} → V_{L,1}` reading the right-shore
  unitary of the datum (`oddU_apply`);
* `famLeafLit_mem_of`: **every leaf literal state of the column form is a realized state of the record placement of
  the odd replica**, read at the literal indices of the coordinates of its record word, when the coupons of the datum
  have their palette states and the edge generators read the replicated edge and its conjugate.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Decision.Spaces
  SymPlGH.Decision.Spaces.Word SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Fine
open SymPlGH.Decision.Compile SymPlGH.Decision.Diagram SymPlGH.Decision.Compile.Bal.OddPal
  SymPlGH.Decision.Compile.Bal.OddCol SymPlGH.Decision.Branch SymPlGH.Decision.ReplicaDatum
open SymPlGH.Decision.Arithmetic (sortedLam sortedWeight)
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

/-! ### Literal indices of record words -/

section Index

variable {L : ExactFieldPresentation} {D : RecordDatum L} (recLetter : Bool → Fin D.letters)

/-- The colours of the coordinates of the record word of a chain word, letter by letter. -/
def recCols {C : Type} (col : ∀ b, Fin (D.letterDim (recLetter b)) → C) :
    ∀ w : List Bool, WordIdx D.letterDim (recWord recLetter w) → List C
  | [], _ => []
  | b :: w, y => col b (y : Fin (D.letterDim (recLetter b)) × WordIdx D.letterDim (recWord recLetter w)).1 ::
      recCols col w (y : Fin (D.letterDim (recLetter b)) × WordIdx D.letterDim (recWord recLetter w)).2

/-- The columns of a record index have one entry per letter of the word. -/
theorem length_recCols {C : Type} (col : ∀ b, Fin (D.letterDim (recLetter b)) → C) :
    ∀ (w : List Bool) (y : WordIdx D.letterDim (recWord recLetter w)), (recCols recLetter col w y).length = w.length
  | [], _ => rfl
  | _ :: w, _ => congrArg Nat.succ (length_recCols col w _)

/-- Mapping the columns of a record index by `f` is taking the columns of the composed colouring. -/
theorem map_recCols {C C' : Type} (col : ∀ b, Fin (D.letterDim (recLetter b)) → C) (f : C → C') :
    ∀ (w : List Bool) (y : WordIdx D.letterDim (recWord recLetter w)),
      (recCols recLetter col w y).map f = recCols recLetter (fun b z => f (col b z)) w y
  | [], _ => rfl
  | _ :: w, _ => congrArg (List.cons _) (map_recCols col f w _)

/-- **The literal index of the coordinates of a record word is the row-major number of their colours**, when the
numberings of the coordinates of the record letters read the numbers of the colours. -/
theorem litIndex_eq_idx {C : Type} [Fintype C] [ColNum C] (col : ∀ b, Fin (D.letterDim (recLetter b)) → C)
    {k : ℕ} (ε : ∀ b, Fin k ≃ Fin (D.letterDim (recLetter b))) (hk : k = Fintype.card C)
    (hcol : ∀ b z, ((ε b).symm z : ℕ) = (ColNum.num (col b z) : ℕ)) :
    ∀ (w : List Bool) (y : WordIdx D.letterDim (recWord recLetter w)),
      litIndex recLetter ε w y = idx (recCols recLetter col w y)
  | [], _ => rfl
  | b :: w, y => by
    show ((ε b).symm (y : Fin (D.letterDim (recLetter b)) × WordIdx D.letterDim (recWord recLetter w)).1 : ℕ) *
        k ^ w.length + litIndex recLetter ε w
          (y : Fin (D.letterDim (recLetter b)) × WordIdx D.letterDim (recWord recLetter w)).2 =
      (ColNum.num (col b (y : Fin (D.letterDim (recLetter b)) × WordIdx D.letterDim (recWord recLetter w)).1) : ℕ) *
        Fintype.card C ^ (recCols recLetter col w
          (y : Fin (D.letterDim (recLetter b)) × WordIdx D.letterDim (recWord recLetter w)).2).length +
        idx (recCols recLetter col w
          (y : Fin (D.letterDim (recLetter b)) × WordIdx D.letterDim (recWord recLetter w)).2)
    rw [hcol, litIndex_eq_idx col ε hk hcol w, length_recCols, hk]

end Index

/-! ### The colours of typed list words of record words -/

section Colours

variable {L : ExactFieldPresentation} {D : RecordDatum L} {F : CodeFamily D.sorts} {qP : ℕ}
  {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} {Lt : Type} {Y : Lt → Type} [∀ a, Fintype (Y a)]
  [∀ a, DecidableEq (Y a)] (ℓ : Fin D.letters → Lt) (recLetter : Bool → Fin D.letters) (tl : Bool → Letter Rp)
  (ε : ∀ b, Index (fun _ : Letter Rp => qP) (.letter (tl b)) ≃ Y (ℓ (recLetter b)))
  (e : ∀ a, Fin (D.letterDim a) ≃ Y (ℓ a))

/-- **The colours of the typed list word of a record word** are those of the coordinates of its letters. -/
theorem lstColours_recTypedEquiv : ∀ (w : List Bool) (y : WordIdx D.letterDim (recWord recLetter w)),
    lstColours (w.map tl) (recTypedEquiv ℓ recLetter tl ε e w y) =
      recCols recLetter (fun b z => ((ε b).symm (e (recLetter b) z) : Fin qP)) w y
  | [], _ => rfl
  | b :: w, y => congrArg (List.cons _) (lstColours_recTypedEquiv w
      (y : Fin (D.letterDim (recLetter b)) × WordIdx D.letterDim (recWord recLetter w)).2)

end Colours

/-! ### The colours of the odd replica -/

section Replica

variable {l r : ℕ} {F : ExactFieldPresentation} {B : Fin l → Fin r → F.K} {P : PrimaryData F B} {w : PrimCert}
  {c : SymPlGH.Decision.Run.SheetCode} {cc : CycCode} [NeZero cc.2.2.1]

/-- The number of colours of the cyclic datum of a certificate is that of the outcome. -/
theorem cc_n_eq (hw : CertMatches w P) (hcc : cycOf c w = some cc) : cc.2.2.1 = P.n :=
  (cycOf_eq hcc).2.1.trans hw.2.2.1.symm

/-- The index of the cyclic datum of a certificate is that of the outcome. -/
theorem cc_t_eq (hw : CertMatches w P) (hcc : cycOf c w = some cc) : cc.1 = P.t :=
  (cycOf_eq hcc).1.trans hw.2.2.2.1.symm

/-- **The literal colours as colours of the replica**: position `i` of a literal colour is digit `3 - i` of the colour
(`digits`, Section 41), so that the number of the colour is the number of the literal colour (`replicaNum`). -/
def oddColour (hn : cc.2.2.1 = P.n) : litC cc ≃ Fin (P.n ^ 4) :=
  (Equiv.arrowCongr Fin.revPerm (finCongr hn)).trans finFunctionFinEquiv

/-- The base-`n` digits of the odd colour of a literal colour are its four entries in reversed order. -/
theorem digits_oddColour (hn : cc.2.2.1 = P.n) (x : litC cc) (i : Fin 4) :
    digits P.n 4 (oddColour hn x) i = Fin.cast hn (x (Fin.rev i : Fin 4)) := by
  show finFunctionFinEquiv.symm (finFunctionFinEquiv ((Equiv.arrowCongr Fin.revPerm (finCongr hn)) x)) i = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- **The decision numbers of the literal colours as colours of the replica**: the number of a literal colour
(`replicaNum`, position `0` most significant) read as that colour of the replica. -/
def oddRepNum (hn : cc.2.2.1 = P.n) : Fin (litQ cc) ≃ Fin (P.n ^ 4) :=
  (finCongr (card_litC (cc := cc)).symm).trans ((ColNum.num (C := litC cc)).symm.trans (oddColour hn))

/-- The inverse of the odd representation numbering is the number of the colour of the odd colouring. -/
theorem oddRepNum_symm_val (hn : cc.2.2.1 = P.n) (y : Fin (P.n ^ 4)) :
    ((oddRepNum hn).symm y : ℕ) = (ColNum.num ((oddColour hn).symm y) : ℕ) :=
  rfl

/-- **The block of the odd replica reads the replicated edge of the datum** at the literal colours:
`∏_i (ζ^{cExp(a_i, b_i)})^{λ_i}` (Section 41: `H_λ = ⊗_i σ_{λ_i}(H)`, with `σ_{λ_i}` the `λ_i`-th power on the
roots of unity of `C`). -/
theorem oddReplica_block (hw : CertMatches w P) (hcc : cycOf c w = some cc) (a b : litC cc) :
    frameEmb (oddReplicaFrame P) ((oddReplicaFrame P).presentation.block (oddColour (cc_n_eq hw hcc) a)
      (oddColour (cc_n_eq hw hcc) b)) = repEdge cc (repDeg cc) a b := by
  obtain ⟨ht, -, he⟩ := cycOf_eq hcc
  unfold repEdge
  show (P.frame.replicaBy (P.cyclic.rootDigits oddLam oddLam_ne)).presentation.field.complexEmbedding
    ((P.frame.replicaBy (P.cyclic.rootDigits oddLam oddLam_ne)).presentation.block
      (oddColour (cc_n_eq hw hcc) a) (oddColour (cc_n_eq hw hcc) b)) = _
  rw [P.frame.replicaBy_presentation_block_apply]
  show (P.cyclic.rootField 4).complexEmbedding (∏ i, (P.cyclic.rootDigits oddLam oddLam_ne i)
    (P.frame.gaugedBlock ((digits P.n 4) (oddColour (cc_n_eq hw hcc) a) i)
      ((digits P.n 4) (oddColour (cc_n_eq hw hcc) b) i))) = _
  rw [map_prod]
  conv_lhs => rw [← Equiv.prod_comp Fin.revPerm]
  refine Finset.prod_congr rfl fun i _ => ?_
  refine (P.cyclic.rootDigits_read oddLam oddLam_ne (Fin.revPerm i) _).trans ?_
  rw [← FramedProductData.presentation_block_eq]
  show F.complexEmbedding (P.frame.presentation.block ((digits P.n 4) (oddColour (cc_n_eq hw hcc) a) (Fin.revPerm i))
    ((digits P.n 4) (oddColour (cc_n_eq hw hcc) b) (Fin.revPerm i))) ^ sortedLam (Fin.rev (Fin.revPerm i)) = _
  rw [SymPlGH.Decision.Primary.primaryFrame_block, hw.2.2.2.2.2.2.2.2.2.2.2.1, digits_oddColour, digits_oddColour,
    Fin.revPerm_apply, Fin.rev_rev, Fin.val_cast, Fin.val_cast, ht, he, ← hw.2.2.2.1]
  rfl

end Replica

/-! ### The datum of the odd replica -/

section Datum

variable {l r : ℕ} {F : ExactFieldPresentation} {B : Fin l → Fin r → F.K} {P : PrimaryData F B} {w : PrimCert}
  {c : SymPlGH.Decision.Run.SheetCode} {cc : CycCode} [NeZero cc.2.2.1]

local notation "Rl" => FramedCyclicPresentation.localPalette (oddReplicaFrame P) (2 ^ P.t)

/-- The left order of the local palette divides `2 ^ (t + 1)`. -/
theorem oddLeft_dvd (hw : CertMatches w P) (hcc : cycOf c w = some cc) : (Rl).leftOrder ∣ 2 ^ (cc.1 + 1) :=
  (localPalette_leftOrder_dvd (oddReplicaFrame P) (2 ^ P.t)).trans
    (by rw [cc_t_eq hw hcc]; exact pow_dvd_pow 2 (Nat.le_succ _))

/-- The right order of the local palette divides `2 ^ (t + 1)`. -/
theorem oddRight_dvd (hw : CertMatches w P) (hcc : cycOf c w = some cc) : (Rl).rightOrder ∣ 2 ^ (cc.1 + 1) :=
  (localPalette_rightOrder_dvd (oddReplicaFrame P) (2 ^ P.t)).trans
    (by rw [cc_t_eq hw hcc]; exact pow_dvd_pow 2 (Nat.le_succ _))

variable (P cc) in
/-- **The right-shore unitary of the odd replica**: the source `V_{R,-1} → V_{L,1}` scaled by `1/√q`, `√q = n²`. -/
def oddU : Matrix (Fin (P.n ^ 4)) (Fin (P.n ^ 4)) ℂ :=
  ((cc.2.2.1 : ℂ) ^ 2)⁻¹ •
    Matrix.of fun y x => frameEmb (oddReplicaFrame P) ((oddReplicaFrame P).presentation.block y x)

/-- The right-shore unitary of the odd replica is a palette map from the odd letter `Rm` to the odd letter `V`. -/
theorem isPaletteMap_oddU (hw : CertMatches w P) (hcc : cycOf c w = some cc) :
    IsPaletteMap (frameEmb (oddReplicaFrame P))
      (X := .letter (oddRm (Rl) (2 ^ (cc.1 + 1)) (oddLeft_dvd hw hcc) (oddRight_dvd hw hcc)))
      (Y := .letter (oddV (Rl) (2 ^ (cc.1 + 1)) (oddLeft_dvd hw hcc) (oddRight_dvd hw hcc))) (oddU P cc) :=
  (isPaletteMap_sourceTurn
    (u := chargeCurrent (Rl) (2 ^ (cc.1 + 1)) (oddLeft_dvd hw hcc) (oddRight_dvd hw hcc) true (-1))
    (o := chargeCurrent (Rl) (2 ^ (cc.1 + 1)) (oddLeft_dvd hw hcc) (oddRight_dvd hw hcc) false 1)
    (by simp only [chargeCurrent, map_neg, map_one]) (by simp only [chargeCurrent, map_one])).smul
      (inv_ne_zero (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne cc.2.2.1))))

/-- **The right-shore unitary of the odd replica reads that of the datum** at the literal colours. -/
theorem oddU_apply (hw : CertMatches w P) (hcc : cycOf c w = some cc) (y z : litC cc) :
    oddU P cc (oddColour (cc_n_eq hw hcc) y) (oddColour (cc_n_eq hw hcc) z) = rightU cc y z := by
  rw [oddU, Matrix.smul_apply, Matrix.of_apply, oddReplica_block hw hcc, smul_eq_mul]
  rfl

/-- The typed letters of the record letters of `W`, `Wᵛ`: the base letters `V = V_{L,1}`, `Vᵛ = V_{L,-1}`. -/
def recTL (b : Bool) : Letter (Rl) :=
  (false, baseCurrent (oddReplicaFrame P) (2 ^ P.t) false (if b then 2 ^ P.t - 1 else 1))

/-- The record letters of the odd replica are the typed base letters `V` and `Vᵛ`. -/
theorem oddRecLetter_eq (hw : CertMatches w P) (hcc : cycOf c w = some cc) (b : Bool) :
    oddRecLetter (cc := cc) (hL := oddLeft_dvd hw hcc) (hR := oddRight_dvd hw hcc) b = recTL (P := P) b := by
  cases b
  · show (false, chargeCurrent (Rl) (2 ^ (cc.1 + 1)) (oddLeft_dvd hw hcc) (oddRight_dvd hw hcc) false 1) =
      (false, PlacedMaskedHadamardForm.leftCyclicCharge (Rl) 1)
    simp only [chargeCurrent, PlacedMaskedHadamardForm.leftCyclicCharge, map_one, Nat.cast_one]
  · show (false, -chargeCurrent (Rl) (2 ^ (cc.1 + 1)) (oddLeft_dvd hw hcc) (oddRight_dvd hw hcc) false 1) =
      (false, baseCurrent (oddReplicaFrame P) (2 ^ P.t) false (2 ^ P.t - 1))
    rw [baseCurrent_left_pred_neg]
    show (false, -chargeCurrent (Rl) (2 ^ (cc.1 + 1)) (oddLeft_dvd hw hcc) (oddRight_dvd hw hcc) false 1) =
      (false, -PlacedMaskedHadamardForm.leftCyclicCharge (Rl) 1)
    simp only [chargeCurrent, PlacedMaskedHadamardForm.leftCyclicCharge, map_one, Nat.cast_one]

end Datum

end SymPlGH.Evaluation.Odd.Record
