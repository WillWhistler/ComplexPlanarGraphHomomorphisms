module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellWireCupPass
public import SymPlGH.Evaluation.Odd.Record.LetterCableFusedCup
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedWireCarry
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellHost.Notation

/-!
# The realized host of the cell passes the cups and caps of the fused letters (Lemma 15.17)

Lemma 15.17 (the passage through a fused letter is the transported cable of the passages through
its wire word), Lemma 15.17 and Section 13.

The passage of the realized host through a fused letter is the cable through its wire word carried along the
identification of the letter with the word. That identification carries the cup of the letter to the nested cup of the
word (`fusedWireIso_carry` on the left shore; given for the source identification on the right shore), so the host
passes the cup of the letter from the cups of the wire letters (`letterCable_fused0_cup`, `letterCable_fused1_cup`),
and, by the snake identities, its cap (`letterCable_fused_cap`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker



namespace RNatCell

open SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)

open scoped Notation.Rn Notation.RLaws Notation.Cfc Notation.YB Notation.RngY Notation.ExtCY_2 Notation.WAY
  Notation.LObjY Notation.AlphY Notation.EActY Notation.CTY Notation.CBaseY Notation.EDagY Notation.EWY Notation.cw
  Notation.crWord

variable {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)
  {Pi : Detectors.Alpha.aread (AlphY).obj U ⟶ Detectors.Alpha.aread (AlphY).obj U}
  (Pp : LetterPasses (AlphY) U e.hom Pi mu.hom u.hom)


variable (hNe : CellNatural Y N R' X E e) (hsn : (Rn).Snake)
  (pass : ∀ c, (Rn).OMap (cellHostWord Y N R' X E U ++ [c]) ([c] ++ cellHostWord Y N R' X E U))
  (hp : ∀ c, (Rn).OBimod (RLaws) (pass c)) (hpass : ∀ b, pass (cw b) = cellHostWirePass Y N R' X E hK hO K Pp b)


open scoped Notation.fw

variable (hs : ∀ c, RecordDatum.ocomp (RLaws) (RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) [c])
    (cellHostE Y N R' X E hK hO K)) (RecordDatum.ocomp (RLaws) (pass c) (RecordDatum.otensor (RLaws)
      (cellHostE Y N R' X E hK hO K) (RecordDatum.oid (RLaws) [c]))) = pass c)

include hNe hsn hp hpass hs in
/-- **The realized host of the cell passes the cup of the fused letter of the left shore** (Lemma 15.17): its passage is
the cable through `[V^v, V]` carried along the matching of coordinates, which carries its cup to the nested cup of
the wire word. -/
theorem letterCable_fused0_cup
    (hpiv : RecordDatum.oadj (RLaws) (RecordDatum.ocup (RLaws) (cw false)) = RecordDatum.ocap (RLaws) (cw true))
    (hf : pass (fw (0 : Fin 2)) =
      RecordDatum.fusedPassO (RLaws) (pass RecordDatum.wireDual) (pass RecordDatum.wire) (X.fusedWireIso E (RLaws))) :
    RecordDatum.ocomp (RLaws) (RecordDatum.letterCable (RLaws) (cellHostE Y N R' X E hK hO K) pass
        [fw (0 : Fin 2),
          (Rn).dual (fw (0 : Fin 2))])
      (RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) (cellHostWord Y N R' X E U))
        (RecordDatum.ocup (RLaws) (fw (0 : Fin 2)))) =
    RecordDatum.ocast (Rn) (List.append_nil _).symm rfl
      (RecordDatum.otensor (RLaws) (RecordDatum.ocup (RLaws) (fw (0 : Fin 2)))
        (cellHostE Y N R' X E hK hO K)) :=
  RecordDatum.letterCable_fused_cup (obimod_cellHostE Y N R' X E hK hO K hNe) hp (cellHostE_idem Y N R' X E hK hO K)
    hs (x := RecordDatum.wireDual) (y := RecordDatum.wire) (X.obimod_fusedWireIso E (RLaws))
    (X.obimod_fusedWireIso E (RLaws)) (X.fusedWireIso_adj_comp E (RLaws)) (X.fusedWireIso_adj_comp E (RLaws)) hf hf
    (RecordDatum.obimod_ocup (RLaws) _) (X.fusedWireIso_carry E)
    (letterCable_wire_cup Y N R' X E hK hO K Pp hNe pass hp hpass)
    (letterCable_wireDual_cup Y N R' X E hK hO K Pp hNe hsn pass hp hpass hpiv)

include hNe hsn hp hpass hs in
/-- **The realized host of the cell passes the cup of the fused letter of the right shore**
(Lemma 15.17): its passage is
the cable through `[V^v, V]` carried along the source identification `S`, given that `S ⊗ S` carries its cup to the
nested cup of the wire word. -/
theorem letterCable_fused1_cup
    (hpiv : RecordDatum.oadj (RLaws) (RecordDatum.ocup (RLaws) (cw false)) = RecordDatum.ocap (RLaws) (cw true))
    {S : (Rn).OMap [fw (1 : Fin 2)] [RecordDatum.wireDual, RecordDatum.wire]}
    (hSb : (Rn).OBimod (RLaws) S) (hSu : RecordDatum.ocomp (RLaws) (RecordDatum.oadj (RLaws) S) S =
      RecordDatum.oid (RLaws) [fw (1 : Fin 2)])
    (hf : pass (fw (1 : Fin 2)) =
      RecordDatum.fusedPassO (RLaws) (pass RecordDatum.wireDual) (pass RecordDatum.wire) S)
    (hcarry : RecordDatum.ocomp (RLaws) (RecordDatum.otensor (RLaws) S S)
        (RecordDatum.ocup (RLaws) (fw (1 : Fin 2))) =
      RecordDatum.ocomp (RLaws) (RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) [RecordDatum.wireDual])
        (RecordDatum.otensor (RLaws) (RecordDatum.ocup (RLaws) RecordDatum.wire)
          (RecordDatum.oid (RLaws) [(Rn).dual RecordDatum.wireDual])))
        (RecordDatum.ocup (RLaws) RecordDatum.wireDual)) :
    RecordDatum.ocomp (RLaws) (RecordDatum.letterCable (RLaws) (cellHostE Y N R' X E hK hO K) pass
        [fw (1 : Fin 2),
          (Rn).dual (fw (1 : Fin 2))])
      (RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) (cellHostWord Y N R' X E U))
        (RecordDatum.ocup (RLaws) (fw (1 : Fin 2)))) =
    RecordDatum.ocast (Rn) (List.append_nil _).symm rfl
      (RecordDatum.otensor (RLaws) (RecordDatum.ocup (RLaws) (fw (1 : Fin 2)))
        (cellHostE Y N R' X E hK hO K)) :=
  RecordDatum.letterCable_fused_cup (obimod_cellHostE Y N R' X E hK hO K hNe) hp (cellHostE_idem Y N R' X E hK hO K)
    hs (x := RecordDatum.wireDual) (y := RecordDatum.wire) hSb hSb hSu hSu hf hf (RecordDatum.obimod_ocup (RLaws) _)
    hcarry (letterCable_wire_cup Y N R' X E hK hO K Pp hNe pass hp hpass)
    (letterCable_wireDual_cup Y N R' X E hK hO K Pp hNe hsn pass hp hpass hpiv)

include hNe hsn hp hs in
/-- **The realized host of the cell passes the cap of a fused letter** (Lemma 13.25): the snake partner of the cup it
passes, the passage through the letter being an isometry up to the projection. -/
theorem letterCable_fused_cap (j : Fin 2)
    (hfu : RecordDatum.ocomp (RLaws) (RecordDatum.oadj (RLaws) (pass (fw j)))
        (pass (fw j)) =
      RecordDatum.otensor (RLaws) (cellHostE Y N R' X E hK hO K)
        (RecordDatum.oid (RLaws) [fw j]))
    (hcup : RecordDatum.ocomp (RLaws) (RecordDatum.letterCable (RLaws) (cellHostE Y N R' X E hK hO K) pass
        [fw j, (Rn).dual (fw j)])
      (RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) (cellHostWord Y N R' X E U))
        (RecordDatum.ocup (RLaws) (fw j))) =
    RecordDatum.ocast (Rn) (List.append_nil _).symm rfl
      (RecordDatum.otensor (RLaws) (RecordDatum.ocup (RLaws) (fw j))
        (cellHostE Y N R' X E hK hO K))) :
    RecordDatum.ocomp (RLaws) (RecordDatum.otensor (RLaws)
        (RecordDatum.ocap (RLaws) (fw j))
        (RecordDatum.oid (RLaws) (cellHostWord Y N R' X E U)))
      (RecordDatum.letterCable (RLaws) (cellHostE Y N R' X E hK hO K) pass
        [(Rn).dual (fw j), fw j]) =
    RecordDatum.ocast (Rn) rfl (List.append_nil _)
      (RecordDatum.otensor (RLaws) (cellHostE Y N R' X E hK hO K)
        (RecordDatum.ocap (RLaws) (fw j))) :=
  RecordDatum.letterCable_cap_of_cup (RLaws) (obimod_cellHostE Y N R' X E hK hO K hNe) hp
    (RecordDatum.obimod_ocup (RLaws) _) (RecordDatum.obimod_ocap (RLaws) _) (cellHostE_idem Y N R' X E hK hO K)
    (hs _) (hs _) hfu (RecordDatum.snake_opened (RLaws) hsn _) (RecordDatum.snake_opened_right (RLaws) hsn _) hcup

end RNatCell

end SymPlGH.Evaluation.Odd.Record
