module

public import SymPlGH.Even.Direct.Route.RouteKeyGates
public import SymPlGH.Even.Direct.CarrierLeftGate

/-!
# The reader squares of the carriers of the route at the gate of `A_L`

For Lemma 14.24: on `W : a → b` the copy `D_(v_a)` is used on the input side of its action and `D_(v_b)`
on the carried side. They match since the carry sends `v_a` to `v_b`. At an `A` gate the reader square is the product of
Lemma 14.13 at grade zero at `a, a, b`; the passage of
every copy `D_v` through `A` is `c_(v,A) = v`, and a carry permutes the copies by `σ_X(v_a) = v_b` (Lemma 14.24).

The carrier `W` of a tag on the path `a → b` at the gate of `A_L` (`routeKeyGateSquare_tag_left`, both orientations):
the packet reader is the class reader `θ(e_J) = E_J`, read by the copy `D_(v_a)`, and the packet square is Lemma 14.13
at the units `a, a, b` restricted to the classes, with the coefficient `(v_a)ᴴ` (`carrierLeft_readerSquare`); the copy
`D_v` passes the dual rail of `A_L` by its own label `v`, read in the table (`railTab_left_variant`). The mate carrier
`Wᵛ` is read by the transported copy `σ_X(v_a) = v_b` (`carryVariantPerm_sourceVariant`), and its square is Lemma
14.13 at the units `b, b, a` (`carrierLeft_readerSquare_dual`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record
  SymPlGH.TwoSorted FieldReaderCycle
open scoped Matrix

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping)

/-- The passage of a copy of the class code through the dual rail of `A_L`, read in the table, is the entry of its
label (Lemma 14.24: `c_(v,A) = v`). -/
theorem railTab_left_variant (w : ClassVariant D DL DR C) (r : ℕ) (m m' : Fin q)
    (x x' : EntranceCodeType D (L := L) (T := T) DR .classCode) :
    star ((routeLetters X).railTab false (.inl w) (r, true) ((routeLetters X).Ts.eZ .classCode x)
      ((routeLetters X).Ts.eZ .classCode x') m' m) = (w.val)ᴴ (x, m') (m, x') := by
  have h := (routeLetters X).localPassage_variant false w m m' x' x
  simp only [EvenTableLetters.railTab, ite_true]
  rw [h]
  rfl

/-- **The packet square of a carrier at the gate of `A_L`, with the passage of its copy through the dual rail read in
the table** (Lemma 14.13 at the units `a, a, b`, Lemma 14.24). -/
theorem tagLeftPacketSquare (tag : RightCarryLabel period phasePeriod) (r : ℕ)
    (x' : (localFamily (R := ClassVariant D DL DR C) (routeCodes X)).X (.inl (sourceVariant D DL DR C tag.start)))
    (m i : Fin q) :
    strandBlockAt (C.packetAt DL.control tag).val.left.operator i m *
        embeddedOperator (diagonalReaderOf (Equiv.refl (carrierFine D DR))) x' =
      ∑ x : (localFamily (R := ClassVariant D DL DR C) (routeCodes X)).X (.inl (sourceVariant D DL DR C tag.start)),
        ∑ m' : Fin q,
        star ((routeLetters X).railTab false (.inl (sourceVariant D DL DR C tag.start)) (r, true)
          ((routeLetters X).Ts.eZ .classCode x) ((routeLetters X).Ts.eZ .classCode x') m' m) •
        (embeddedOperator (diagonalReaderOf (Equiv.refl (carrierFine D DR))) x *
          strandBlockAt (C.packetAt DL.control tag).val.left.operator i m') := by
  rw [strandBlockAt_fin]
  refine (carrierLeft_readerSquare D DL DR C tag i m x').trans
    (Fintype.sum_equiv (Equiv.refl _) _ _ fun x => Finset.sum_congr rfl fun m' _ => ?_)
  rw [strandBlockAt_fin]
  exact congrArg (· • _) (railTab_left_variant X (sourceVariant D DL DR C tag.start) r m m' x x').symm

/-- **The packet square of the mate carrier at the gate of `A_L`** (Lemma 14.13 at the units `b, b, a`, Lemma 14.24):
the mate carrier is read by the transported copy `σ_X(v_a) = v_b`. -/
theorem tagLeftPacketSquare_dual (tag : RightCarryLabel period phasePeriod) (r : ℕ)
    (x' : (localFamily (R := ClassVariant D DL DR C) (routeCodes X)).X
      (.inl (carryVariantPerm D DL DR C X.fixed X.finite tag (sourceVariant D DL DR C tag.start))))
    (m i : Fin q) :
    strandBlockAt (oppositeProbePassage (C.packetAt DL.control tag).val.left.operator) i m *
        embeddedOperator (diagonalReaderOf (Equiv.refl (carrierFine D DR))) x' =
      ∑ x : (localFamily (R := ClassVariant D DL DR C) (routeCodes X)).X
          (.inl (carryVariantPerm D DL DR C X.fixed X.finite tag (sourceVariant D DL DR C tag.start))),
        ∑ m' : Fin q,
        star ((routeLetters X).railTab false
          (.inl (carryVariantPerm D DL DR C X.fixed X.finite tag (sourceVariant D DL DR C tag.start))) (r, true)
          ((routeLetters X).Ts.eZ .classCode x) ((routeLetters X).Ts.eZ .classCode x') m' m) •
        (embeddedOperator (diagonalReaderOf (Equiv.refl (carrierFine D DR))) x *
          strandBlockAt (oppositeProbePassage (C.packetAt DL.control tag).val.left.operator) i m') := by
  have hw : (carryVariantPerm D DL DR C X.fixed X.finite tag (sourceVariant D DL DR C tag.start)).val =
      codeStrandL D DL DR C tag.finish .classCode :=
    congrArg Subtype.val (carryVariantPerm_sourceVariant D DL DR C X.fixed X.finite tag)
  rw [strandBlockAt_fin]
  refine (carrierLeft_readerSquare_dual D DL DR C tag i m x').trans
    (Fintype.sum_equiv (Equiv.refl _) _ _ fun x => Finset.sum_congr rfl fun m' _ => ?_)
  rw [strandBlockAt_fin]
  have e := railTab_left_variant X (carryVariantPerm D DL DR C X.fixed X.finite tag
    (sourceVariant D DL DR C tag.start)) r m m' x x'
  rw [hw] at e
  exact congrArg (· • _) e.symm

/-- **The carrier of a tag has the reader square at the gate of `A_L`, in both orientations** (Lemma 14.24: at an `A`
gate the reader square is the product of Lemma 14.13 at grade zero at `a, a, b`): the class reader of `W`, read
by the copy `D_(v_a)`, and the mate class reader of `Wᵛ`, read by `D_(v_b)`, moved to the coordinates of the letter,
with each copy passing the dual rail of `A_L` by its own label. -/
theorem routeKeyGateSquare_tag_left (tag : RightCarryLabel period phasePeriod) (o : Bool) :
    RouteKeyGateSquare X R (.inl (.inl tag)) o false := by
  cases o
  · intro x' m i a' a
    simp only [routeKeyLabelledName_reader_tag]
    exact readerSquare_matrix_conj (F₀ := routeCodes X) (t := .inl (sourceVariant D DL DR C tag.start))
      (fun x => embeddedOperator (diagonalReaderOf (Equiv.refl (carrierFine D DR))) x)
      (tagChange X tag) (letterChange_iso (routeLetters X) _) q q
      (fun t => (routeLetters X).railTab false t ((routeTable X R).L.strand false, true))
      (fun c j => (routeLetters X).Ts.eZ c j) (strandBlockAt (C.packetAt DL.control tag).val.left.operator)
      (fun i m a' a => (routeLetters X).K.complexEmbedding
        ((routeLetters X).pass false (tableLetterIndex D DL DR (.inl (.inl tag)), false) i m a' a))
      (fun i m a' a => keyPass_conj_tag X tag false i m a' a)
      (fun x' m i => tagLeftPacketSquare X tag _ x' m i) x' m i a' a
  · intro x' m i a' a
    simp only [routeKeyLabelledName_readerDual_tag]
    exact readerSquare_matrix_conj (F₀ := routeCodes X)
      (t := .inl (carryVariantPerm D DL DR C X.fixed X.finite tag (sourceVariant D DL DR C tag.start)))
      (fun x => embeddedOperator (diagonalReaderOf (Equiv.refl (carrierFine D DR))) x)
      ((tagChange X tag).map star) (map_star_iso (letterChange_iso (routeLetters X) _)) q q
      (fun t => (routeLetters X).railTab false t ((routeTable X R).L.strand false, true))
      (fun c j => (routeLetters X).Ts.eZ c j)
      (strandBlockAt (oppositeProbePassage (C.packetAt DL.control tag).val.left.operator))
      (fun i m a' a => (routeLetters X).K.complexEmbedding
        ((routeLetters X).pass false (tableLetterIndex D DL DR (.inl (.inl tag)), true) i m a' a))
      (fun i m a' a => keyPass_conj_tag_dual X tag false i m a' a)
      (fun x' m i => tagLeftPacketSquare_dual X tag _ x' m i) x' m i a' a

/-- **The carrier of a tag has the reader square at the gates of both strands, in both orientations** (Lemma 14.24):
Lemma 14.13 at the gate of `A_L`, the evaluation identity of Lemma 14.13 restricted to `θ(D)` at the gate of `A_R`. -/
theorem routeKeyGateSquare_tag (tag : RightCarryLabel period phasePeriod) (o s : Bool) :
    RouteKeyGateSquare X R (.inl (.inl tag)) o s := by
  cases s
  · exact routeKeyGateSquare_tag_left X R tag o
  · exact routeKeyGateSquare_tag_right X R tag o

/-- **The passages of the dual rails carry the readers of the letters, from the reader squares of the bank keys**
(Lemma 14.24): the carriers have their reader squares at both gates
(`routeKeyGateSquare_tag`), so the reader squares of the currents, pads and field currents at the gates of both strands
give the code form of the reader square of every letter at the passage of the dual rail of every shore at every right
lift. -/
theorem routeTD_rail_letterCode_of_bankSquares
    (hbank : ∀ k : EntranceTableKey D period phasePeriod DL DR,
      (∀ tag : RightCarryLabel period phasePeriod, k ≠ .inl (.inl tag)) → ∀ o s, RouteKeyGateSquare X R k o s)
    (sh : Bool) (z : Letter) (ρ : Equiv.Perm (ClassVariant D DL DR C)) :
    (routeTD X R).LetterCode
      ((routeTD X R).lo (typedLetter (tablePerm D DL DR C X.fixed X.finite) (canonLetter (routeKeyData X R).names z)
        (railLineLift (tablePerm D DL DR C X.fixed X.finite) (routeKeyData X R).names z ρ)))
      ((routeTD X R).lo (typedLetter (tablePerm D DL DR C X.fixed X.finite) ((routeTable X R).L.strand sh, true) ρ))
      ((routeTD X R).lo (typedLetter (tablePerm D DL DR C X.fixed X.finite) ((routeTable X R).L.strand sh, true)
        (railLineLift (tablePerm D DL DR C X.fixed X.finite) (routeKeyData X R).names z ρ)))
      ((railSwapMatrix (routeTD X R) (routeDatumAt X R) (tablePerm D DL DR C X.fixed X.finite) (routeRotIdx X R sh)
        ((routeTable X R).L.strand sh, true) z ρ).map (routeLetters X).K.complexEmbedding) := by
  refine routeTD_rail_letterCode_of_keySquares X R (fun k o s => ?_) sh z ρ
  rcases k with ((tag | k) | k)
  · exact routeKeyGateSquare_tag X R tag o s
  · exact hbank _ (fun tag h => by cases h) o s
  · exact hbank _ (fun tag h => by cases h) o s

end SymPlGH.Record.Direct
