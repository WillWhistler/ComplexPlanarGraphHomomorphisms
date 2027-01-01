module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QCutHkeyQ
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QCutImplPortsQ
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QCfgBlindConj
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Notation

/-!
# The keyed sector-blind matrix parts of the gates through implementers at the cut, type Q

See Lemma 17.27.

When the fibres of the coupon map of an edge, a line exchange, a field insertion, an odd field or an odd leaf carry
the units of the gauge through the implementers of its gate (Lemma 17.27: the units of the output are the images
under the implementers), the sector-blind matrix part of the configured family at its atom carries the units of the
slots of the matrix parts through the implementers (`cfgBlind_conj_ws`, `cfgBlind_conj_in_ws`), so with its nonzero
entries in the sets of the ports it is keyed at the keys of the implementers with rank one off its carrier
(`edge_hkey_cfg_impl`, …): the hypotheses `hkey` of the letters read off the gates by their sets of keys.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp CodeLegs
open Matrix
open scoped Matrix BigOperators

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {N : ℕ} [NeZero N] {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} {ρ : CompiledRoles T N W}
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {R : RegularFibre F J₀} {P : PlainPalette R line neutral evenSort reader} {σ' : Fin T.letters → ι}
  {LB : LetterBends ρ F σ'} {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ} [NeZero B]
  {ML MR : ∀ y : Option ι, Blk → Fin B → Fin B → ∀ l m : J₀, Matrix (R.Idx (.letter y) l m) (R.Idx (.letter y) l m) ℂ}
  {G' : Type} [Fintype G'] [DecidableEq G']
  {TA : G' → ∀ l m : J₀, Matrix (R.Idx (.letter (someL σ' (ρ.letter .even))) l m)
    (R.Idx (.letter (someL σ' (ρ.letter .even))) l m) ℂ}
  {ιg : G' → G'} {blkOf : G' → Blk × Blk} {K : ℕ}
  {PX : ∀ (b : Bool) (l m : J₀), Matrix (R.Idx (.letter (letterX ρ σ' b)) l m)
    (R.Idx (.letter (letterX ρ σ' b)) l m) ℂ}

open scoped Notation.LA_strands

variable {V : ∀ (y : Option ι) (l m : J₀), Matrix (R.Idx (.letter y) l m) (R.Idx (.letter y) l m) ℂ}
  {famA : ∀ l m : J₀, R.Idx (.letter LA) l m → G'} {multA : ∀ l m : J₀, R.Idx (.letter LA) l m → Fin 2}
  {rowA colA : ∀ l m : J₀, R.Idx (.letter LA) l m → Fin B}
  {blkX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Blk × Blk}
  {rowX colX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Fin B}
  {multX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Fin K}
  {liveX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Bool}
  {πX : ∀ l m : J₀, R.Idx (.letter (letterX ρ σ' true)) l m ≃ R.Idx (.letter (letterX ρ σ' false)) m l}
  {lA GrA : ∀ l m : J₀, Matrix (R.Idx (.letter LA) l m) (R.Idx (.letter LA) l m) ℂ}
  {lX rX GrX : ∀ (b : Bool) (l m : J₀), Matrix (R.Idx (.letter (letterX ρ σ' b)) l m)
    (R.Idx (.letter (letterX ρ σ' b)) l m) ℂ} {Mq : QMultCoords K}

open scoped Notation.FamQ Notation.RowQ Notation.ColQ Notation.BlkQ Notation.MultQ Notation.LiveQ

namespace CutGaugeQ

variable (hQ : CutGaugeQ ρ P σ' LB ML MR TA ιg blkOf PX V famA multA rowA colA blkX rowX colX multX liveX πX lA GrA
    lX rX GrX Mq)

variable (ρ σ') (g₀ : G') (m₀ : Fin K) (rest : Fin K → Fin K) [Nonempty Blk]

open scoped Notation.GG_2_strands Notation.PG Notation.QTup Notation.TupQ Notation.CRow Notation.CCol Notation.CoreOf
  Notation.RowOf Notation.ColOf

variable (hσ : Function.Injective σ')

variable (hlA2 : ∀ l m, lA l m * lA l m = 1) (hlX2 : ∀ b l m, lX b l m * lX b l m = PX b l m)
  {Gq : Type} [_root_.Group Gq] [DecidableEq Gq] (gr : ∀ x (l l' : J₀), R.Idx (.letter (someL σ' x)) l l' → Gq)
  (hrest : ∀ k k', rest k = rest k' → Mq.bit k = Mq.bit k' → k = k') (hrest_tog : ∀ k, rest (Mq.tog k) = rest k)
  (hline : ∀ (ℓ : LineLetter N) (l l' : J₀),
    Subsingleton (R.Idx (.letter (someL σ' (ρ.letter (CompiledLetter.ofLine ℓ)))) l l'))
  (hgrA : ∀ l m (c c' : R.Idx (.letter LA) l m), famA l m c = famA l m c' →
    gr (ρ.letter .even) l m c = gr (ρ.letter .even) l m c')
  (hgrX : ∀ b l m (c c' : R.Idx (.letter (letterX ρ σ' b)) l m),
    gr (ρ.letter (.odd b)) l m c = gr (ρ.letter (.odd b)) l m c')
  (hdet : ∀ x (l l₁ l₂ : J₀) (i : R.Idx (.letter (someL σ' x)) l l₁) (j : R.Idx (.letter (someL σ' x)) l l₂),
    gr x l l₁ i = gr x l l₂ j → l₁ = l₂)

open scoped Notation.QT_strands SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.QC Notation.K₀ Notation.LK Notation.TupF

open Classical

variable {d : ℕ} (Pt : ∀ x : Fin T.letters, Fin d → Matrix (Fin (pdim PG (someL σ') x)) (Fin (pdim PG (someL σ') x)) ℂ)

variable [Nonempty Gq] {sd : ℕ} [NeZero sd] (crd : Gq × Fin (qCodeN σ' P G' Blk B K) ↪ Fin sd) (tg : Fin d → G')
  (hPt : ∀ v t, InSupp (Pt (ρ.letter .even) v) t → Option.map Prod.fst (CoreOf _ t).2.1 = some (tg v))
  (blkXv : Bool → Fin d → Blk × Blk)
  (hblkX : ∀ b v t, InSupp (Pt (ρ.letter (.odd b)) v) t → (CoreOf _ t).2.2.1 = blkXv b v)
  (roleOf : Fin T.signature.coupons → CompiledRole N W)
  (Pr Pg : ∀ x : Fin T.letters, ℕ → Matrix (Fin (pdim PG (someL σ') x)) (Fin (pdim PG (someL σ') x)) ℂ)
  (hPl : ∀ x t s s', Pr x t s s' ≠ 0 → coordLabels PG (someL σ') x s = coordLabels PG (someL σ') x s')
  (hPgl : ∀ x t s s', Pg x t s s' ≠ 0 → coordLabels PG (someL σ') x s = coordLabels PG (someL σ') x s')
  (hcP : ∀ b i r s x t, letterOps (ActsT ρ) (hQ.cutSlotQ hσ b) i r s x * Pr x t =
    Pr x t * letterOps (ActsT ρ) (hQ.cutSlotQ hσ b) i r s x)
  (hcPg : ∀ b i r s x t, letterOps (ActsT ρ) (hQ.cutSlotQ hσ b) i r s x * Pg x t =
    Pg x t * letterOps (ActsT ρ) (hQ.cutSlotQ hσ b) i r s x)
  (Ψ : ∀ a : RefAtom (withReaders T.signature), ∀ b c : J₀,
    Matrix ((PG).Idx (ofList (someL σ') ((withReaders T.signature).output a.1)) b c)
      ((PG).Idx (ofList (someL σ') ((withReaders T.signature).input a.1)) b c) ℂ)
  (sec : ∀ x, Fin ((hQ.qCoords hlA2 hlX2 hσ).dim₀ x) → Fin 2)
  (hsec : ∀ b x h m r, sec x ((hQ.slotQ hσ hlA2 hlX2 b x h).set m r) = sec x m)
  (Bt : ∀ a : RefAtom (withReaders T.signature), J₀ → J₀ → Fin 2 →
    Matrix (WordIdx (hQ.qCoords hlA2 hlX2 hσ).μx ((withReaders T.signature).output a.1))
      (WordIdx (hQ.qCoords hlA2 hlX2 hσ).μx ((withReaders T.signature).input a.1)) ℂ)
  (hub : ∀ a : RefAtom (withReaders T.signature), Fin ((withReaders T.signature).output a.1).length ⊕
    Fin ((withReaders T.signature).input a.1).length)

open scoped Notation.CF_strands Notation.BM Notation.QPS Notation.STR SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.AC
  Notation.WOC Notation.WIC Notation.WOK Notation.WIK Notation.AK Notation.UQ


set_option hygiene false in
local notation "CBR" bo:max bi:max J:max k:max mo:max mi:max ho:max hi:max hao:max hai:max =>
  hQ.cfgBlind_conj_ws hσ hlA2 hlX2 roleOf Pr Pg hPl hPgl hcP hcPg Ψ sec hsec Bt hub bo bi J (AK k) lb lc mo mi ho hi
    hao hai

include hPt hPl hPgl hcP hcPg hsec hblkX in
/-- **The sector-blind matrix part of the configured family at an edge through its two implementers is keyed at the
reversal pairs and its carrier, with rank one off the carrier** (`edge_keyed_cut_impl`), when the fibres of its coupon
map carry the right units of its input, the indices exchanged, to the images under `JΨ` of the left units of its output
(`hF1`) and the left units to the images under `JΦ` of the right units (`hF2`). -/
theorem edge_hkey_cfg_impl
    (hcPt : ∀ bb x i r s v, letterOps (ActsT ρ) (hQ.cutSlotQ hσ bb) i r s x * Pt x v =
      Pt x v * letterOps (ActsT ρ) (hQ.cutSlotQ hσ bb) i r s x)
    (b : Bool) (rr : TagRefs) (lb lc : J₀) (JΨ JΦ : UnitImpl Blk B)
    (hF1 : ∀ (i : Blk) (r r' : Fin B), Ψ (AK (.edge b)) lb lc *
        shapeAt PG (someL σ') (gUnits GG σ' MR i r' r) (WIK (.edge b)) 0 lb lc =
      shapeAt PG (someL σ') (gUnits GG σ' (unitConjF JΨ ML) i r r') (WOK (.edge b)) 0 lb lc * Ψ (AK (.edge b)) lb lc)
    (hF2 : ∀ (i : Blk) (r r' : Fin B), Ψ (AK (.edge b)) lb lc *
        shapeAt PG (someL σ') (gUnits GG σ' ML i r' r) (WIK (.edge b)) 0 lb lc =
      shapeAt PG (someL σ') (gUnits GG σ' (unitConjF JΦ MR) i r r') (WOK (.edge b)) 0 lb lc * Ψ (AK (.edge b)) lb lc)
    (lo li : ℕ) (vo vi : ℕ → Fin d) (Lo Li : ℕ → J₀ × J₀)
    (hnz : ∀ o i, (BM) (AK (.edge b)) lb lc o i ≠ 0 →
      WordIn₀ (QPS lo vo Lo) (WOK (.edge b)) o ∧ WordIn₀ (QPS li vi Li) (WIK (.edge b)) i) :
    KeyedBy (cutEdgeKeys b) (edgePos crd) (fun o i => (BM) (AK (.edge b)) lb lc o i) (STR (WOK (.edge b)))
        (STR (WIK (.edge b))) ∧
      KeysSep (cutEdgeKeys b) (if b then 2 else 1) (edgePos crd) (fun o i => (BM) (AK (.edge b)) lb lc o i)
        (STR (WOK (.edge b))) (STR (WIK (.edge b))) := by
  have hX : ActsT ρ (ρ.letter (.odd b)) := Or.inr ⟨b, rfl⟩
  have hwo := edge_output ρ b
  have hwi := edge_input ρ b
  have ho0 : 0 < (WOK (.edge b)).length := by rw [hwo]; simp
  have hao0 : ActsT ρ (WOK (.edge b))[0] := by rw [getElem_of_eq' hwo]; exact hX
  have hi0 : 0 < (WIK (.edge b)).length := by rw [hwi]; simp
  have hai0 : ActsT ρ (WIK (.edge b))[0] := by rw [getElem_of_eq' hwi]; exact hX
  refine hQ.edge_keyed_cut_impl ρ σ' g₀ m₀ rest hσ hlA2 hlX2 gr hrest hrest_tog hline hgrA hgrX hdet Pt crd tg hPt
    blkXv hblkX hcPt b JΨ JΦ.tr hX hwo hwi ho0 hi0 hao0 hai0 _ (fun i p q => ?_) (fun i p q => ?_) lo li vo vi Lo Li hnz
  · refine (CBR false true JΨ (.edge b) 0 0 ho0 hi0 hao0 hai0) i i p q p q ?_
    rw [shapeAt_congr PG (someL σ') _ _ _ 0 ho0 (hQ.colBlocks_conjRow hσ JΨ i p q _ hao0)]
    exact (hF1 i p q).symm
  · refine (CBR true false JΦ.tr (.edge b) 0 0 ho0 hi0 hao0 hai0) i i p q p q ?_
    rw [shapeAt_congr PG (someL σ') _ _ _ 0 ho0 (hQ.colBlocks_conjCol hσ JΦ i q p _ hao0)]
    exact (hF2 i q p).symm

include hPt hPl hPgl hcP hcPg hsec hblkX in
/-- **The sector-blind matrix part of the configured family at a line exchange through its two implementers is keyed
at the row and the column of its typed `X` and its carrier, with rank one off the carrier** (`exch_keyed_cut_impl`),
when the fibres of its coupon map carry the left and the right units of the `X` of its input to the images under `JL`
and `JR` of those of its output (`hF1`, `hF2`). -/
theorem exch_hkey_cfg_impl
    (hcPt : ∀ bb x i r s v, letterOps (ActsT ρ) (hQ.cutSlotQ hσ bb) i r s x * Pt x v =
      Pt x v * letterOps (ActsT ρ) (hQ.cutSlotQ hσ bb) i r s x)
    (ℓ : LineLetter N) (b : Bool) (rr : TagRefs) (lb lc : J₀) (JL JR : UnitImpl Blk B)
    (hF1 : ∀ (i : Blk) (r r' : Fin B),
      shapeAt PG (someL σ') (gUnits GG σ' (unitConjF JL ML) i r r') (WOK (.exch ℓ b)) 0 lb lc *
          Ψ (AK (.exch ℓ b)) lb lc =
        Ψ (AK (.exch ℓ b)) lb lc * shapeAt PG (someL σ') (gUnits GG σ' ML i r r') (WIK (.exch ℓ b)) 1 lb lc)
    (hF2 : ∀ (i : Blk) (r r' : Fin B),
      shapeAt PG (someL σ') (gUnits GG σ' (unitConjF JR MR) i r r') (WOK (.exch ℓ b)) 0 lb lc *
          Ψ (AK (.exch ℓ b)) lb lc =
        Ψ (AK (.exch ℓ b)) lb lc * shapeAt PG (someL σ') (gUnits GG σ' MR i r r') (WIK (.exch ℓ b)) 1 lb lc)
    (lo li : ℕ) (vo vi : ℕ → Fin d) (Lo Li : ℕ → J₀ × J₀)
    (hnz : ∀ o i, (BM) (AK (.exch ℓ b)) lb lc o i ≠ 0 →
      WordIn₀ (QPS lo vo Lo) (WOK (.exch ℓ b)) o ∧ WordIn₀ (QPS li vi Li) (WIK (.exch ℓ b)) i) :
    KeyedBy (cutExchKeys ℓ b) (exchPos crd) (fun o i => (BM) (AK (.exch ℓ b)) lb lc o i) (STR (WOK (.exch ℓ b)))
        (STR (WIK (.exch ℓ b))) ∧
      KeysSep (cutExchKeys ℓ b) (if b then 2 else 1) (exchPos crd) (fun o i => (BM) (AK (.exch ℓ b)) lb lc o i)
        (STR (WOK (.exch ℓ b))) (STR (WIK (.exch ℓ b))) := by
  have hX : ActsT ρ (ρ.letter (.odd b)) := Or.inr ⟨b, rfl⟩
  have hwo := exch_output ρ ℓ b
  have hwi := exch_input ρ ℓ b
  have ho0 : 0 < (WOK (.exch ℓ b)).length := by rw [hwo]; simp
  have hao0 : ActsT ρ (WOK (.exch ℓ b))[0] := by rw [getElem_of_eq' hwo]; exact hX
  have hi1 : 1 < (WIK (.exch ℓ b)).length := by rw [hwi]; simp
  have hai1 : ActsT ρ (WIK (.exch ℓ b))[1] := by rw [getElem_of_eq' hwi]; exact hX
  refine hQ.exch_keyed_cut_impl ρ σ' g₀ m₀ rest hσ hlA2 hlX2 gr hrest hrest_tog hline hgrA hgrX hdet Pt crd tg hPt
    blkXv hblkX hcPt b ℓ JL JR.tr hX hwo hwi ho0 hi1 hao0 hai1 _ (fun i p q => ?_) (fun i p q => ?_) lo li vo vi Lo Li
    hnz
  · refine (CBR false false JL (.exch ℓ b) 0 1 ho0 hi1 hao0 hai1) i i p q p q ?_
    rw [shapeAt_congr PG (someL σ') _ _ _ 0 ho0 (hQ.colBlocks_conjRow hσ JL i p q _ hao0)]
    exact hF1 i p q
  · refine (CBR true true JR.tr (.exch ℓ b) 0 1 ho0 hi1 hao0 hai1) i i p q p q ?_
    rw [shapeAt_congr PG (someL σ') _ _ _ 0 ho0 (hQ.colBlocks_conjCol hσ JR i q p _ hao0)]
    exact hF2 i q p

include hPt hPl hPgl hcP hcPg hsec in
/-- **The sector-blind matrix part of the configured family at the insertion of an even field through its two
implementers is keyed at the row and the column of its `A` and the line, with rank one off the line**
(`evenField_keyed_cut_impl`), when the fibres of its coupon map carry the left and the right units of the `A` of its
input to the images under `JL` and `JR` of those of its output (`hF1`, `hF2`). -/
theorem evenField_hkey_cfg_impl
    (hcPt : ∀ bb x i r s v, letterOps (ActsT ρ) (hQ.cutSlotQ hσ bb) i r s x * Pt x v =
      Pt x v * letterOps (ActsT ρ) (hQ.cutSlotQ hσ bb) i r s x)
    (r₀ : Fin N) (rr : TagRefs) (lb lc : J₀) (JL JR : UnitImpl Blk B)
    (hF1 : ∀ (i : Blk) (r r' : Fin B),
      shapeAt PG (someL σ') (gUnits GG σ' (unitConjF JL ML) i r r') (WOK (.evenField r₀)) 0 lb lc *
          Ψ (AK (.evenField r₀)) lb lc =
        Ψ (AK (.evenField r₀)) lb lc * shapeAt PG (someL σ') (gUnits GG σ' ML i r r') (WIK (.evenField r₀)) 1 lb lc)
    (hF2 : ∀ (i : Blk) (r r' : Fin B),
      shapeAt PG (someL σ') (gUnits GG σ' (unitConjF JR MR) i r r') (WOK (.evenField r₀)) 0 lb lc *
          Ψ (AK (.evenField r₀)) lb lc =
        Ψ (AK (.evenField r₀)) lb lc * shapeAt PG (someL σ') (gUnits GG σ' MR i r r') (WIK (.evenField r₀)) 1 lb lc)
    (lo li : ℕ) (vo vi : ℕ → Fin d) (Lo Li : ℕ → J₀ × J₀)
    (hnz : ∀ o i, (BM) (AK (.evenField r₀)) lb lc o i ≠ 0 →
      WordIn₀ (QPS lo vo Lo) (WOK (.evenField r₀)) o ∧ WordIn₀ (QPS li vi Li) (WIK (.evenField r₀)) i) :
    KeyedBy (fun j => j = 1 ∨ j = 0 ∨ j = 2) (evenFieldPos crd) (fun o i => (BM) (AK (.evenField r₀)) lb lc o i)
        (STR (WOK (.evenField r₀))) (STR (WIK (.evenField r₀))) ∧
      KeysSep (fun j => j = 1 ∨ j = 0 ∨ j = 2) 0 (evenFieldPos crd) (fun o i => (BM) (AK (.evenField r₀)) lb lc o i)
        (STR (WOK (.evenField r₀))) (STR (WIK (.evenField r₀))) := by
  have hA : ActsT ρ (ρ.letter .even) := Or.inl rfl
  have hwo := evenField_output ρ r₀
  have hwi := evenField_input ρ r₀
  have ho0 : 0 < (WOK (.evenField r₀)).length := by rw [hwo]; simp
  have hao0 : ActsT ρ (WOK (.evenField r₀))[0] := by rw [getElem_of_eq' hwo]; exact hA
  have hi1 : 1 < (WIK (.evenField r₀)).length := by rw [hwi]; simp
  have hai1 : ActsT ρ (WIK (.evenField r₀))[1] := by rw [getElem_of_eq' hwi]; exact hA
  refine hQ.evenField_keyed_cut_impl ρ σ' g₀ m₀ rest hσ hlA2 hlX2 gr hrest hrest_tog hline hgrA hgrX hdet Pt crd tg
    hPt hcPt (r₀, false) JL JR.tr hA hwo hwi ho0 hi1 hao0 hai1 _ (fun i p q => ?_) (fun i p q => ?_) lo li vo vi Lo Li
    hnz
  · refine (CBR false false JL (.evenField r₀) 0 1 ho0 hi1 hao0 hai1) i i p q p q ?_
    rw [shapeAt_congr PG (someL σ') _ _ _ 0 ho0 (hQ.colBlocks_conjRow hσ JL i p q _ hao0)]
    exact hF1 i p q
  · refine (CBR true true JR.tr (.evenField r₀) 0 1 ho0 hi1 hao0 hai1) i i p q p q ?_
    rw [shapeAt_congr PG (someL σ') _ _ _ 0 ho0 (hQ.colBlocks_conjCol hσ JR i q p _ hao0)]
    exact hF2 i q p

include hPt hPl hPgl hcP hcPg hsec hblkX in
/-- **The sector-blind matrix part of the configured family at the insertion of an odd field through its two
implementers is keyed at the row and the column of its `X` against those of the `A` after the line and at the
multiplicity strand of the `X`, with rank one off the carrier** (`oddField_keyed_cut_impl`), when the fibres of its
coupon map carry the left and the right units of the `A` of its input to the images under `JL` and `JR` of those of the
`X` of its output (`hF1`, `hF2`). -/
theorem oddField_hkey_cfg_impl
    (hcPt : ∀ bb x i r s v, letterOps (ActsT ρ) (hQ.cutSlotQ hσ bb) i r s x * Pt x v =
      Pt x v * letterOps (ActsT ρ) (hQ.cutSlotQ hσ bb) i r s x)
    (r₀ : Fin N) (b : Bool) (rr : TagRefs) (lb lc : J₀) (JL JR : UnitImpl Blk B)
    (hF1 : ∀ (i : Blk) (r r' : Fin B),
      shapeAt PG (someL σ') (gUnits GG σ' (unitConjF JL ML) i r r') (WOK (.oddField r₀ b)) 0 lb lc *
          Ψ (AK (.oddField r₀ b)) lb lc =
        Ψ (AK (.oddField r₀ b)) lb lc * shapeAt PG (someL σ') (gUnits GG σ' ML i r r') (WIK (.oddField r₀ b)) 1 lb lc)
    (hF2 : ∀ (i : Blk) (r r' : Fin B),
      shapeAt PG (someL σ') (gUnits GG σ' (unitConjF JR MR) i r r') (WOK (.oddField r₀ b)) 0 lb lc *
          Ψ (AK (.oddField r₀ b)) lb lc =
        Ψ (AK (.oddField r₀ b)) lb lc * shapeAt PG (someL σ') (gUnits GG σ' MR i r r') (WIK (.oddField r₀ b)) 1 lb lc)
    (lo li : ℕ) (vo vi : ℕ → Fin d) (Lo Li : ℕ → J₀ × J₀)
    (hnz : ∀ o i, (BM) (AK (.oddField r₀ b)) lb lc o i ≠ 0 →
      WordIn₀ (QPS lo vo Lo) (WOK (.oddField r₀ b)) o ∧ WordIn₀ (QPS li vi Li) (WIK (.oddField r₀ b)) i) :
    KeyedBy (fun j => j = 1 ∨ j = 3 ∨ j = 2) (oddFieldPos crd) (fun o i => (BM) (AK (.oddField r₀ b)) lb lc o i)
        (STR (WOK (.oddField r₀ b))) (STR (WIK (.oddField r₀ b))) ∧
      KeysSep (fun j => j = 1 ∨ j = 3 ∨ j = 2) 3 (oddFieldPos crd) (fun o i => (BM) (AK (.oddField r₀ b)) lb lc o i)
        (STR (WOK (.oddField r₀ b))) (STR (WIK (.oddField r₀ b))) := by
  have hA : ActsT ρ (ρ.letter .even) := Or.inl rfl
  have hX : ActsT ρ (ρ.letter (.odd b)) := Or.inr ⟨b, rfl⟩
  have hwo := oddField_output ρ r₀ b
  have hwi := oddField_input ρ r₀ b
  have ho0 : 0 < (WOK (.oddField r₀ b)).length := by rw [hwo]; simp
  have hao0 : ActsT ρ (WOK (.oddField r₀ b))[0] := by rw [getElem_of_eq' hwo]; exact hX
  have hi1 : 1 < (WIK (.oddField r₀ b)).length := by rw [hwi]; simp
  have hai1 : ActsT ρ (WIK (.oddField r₀ b))[1] := by rw [getElem_of_eq' hwi]; exact hA
  refine hQ.oddField_keyed_cut_impl ρ σ' g₀ m₀ rest hσ hlA2 hlX2 gr hrest hrest_tog hline hgrA hgrX hdet Pt crd tg
    hPt blkXv hblkX hcPt (r₀, !b) b JL JR.tr hA hX hwo hwi ho0 hi1 hao0 hai1 _ (fun i p q => ?_) (fun i p q => ?_)
    lo li vo vi Lo Li hnz
  · refine (CBR false false JL (.oddField r₀ b) 0 1 ho0 hi1 hao0 hai1) i i p q p q ?_
    rw [shapeAt_congr PG (someL σ') _ _ _ 0 ho0 (hQ.colBlocks_conjRow hσ JL i p q _ hao0)]
    exact hF1 i p q
  · refine (CBR true true JR.tr (.oddField r₀ b) 0 1 ho0 hi1 hao0 hai1) i i p q p q ?_
    rw [shapeAt_congr PG (someL σ') _ _ _ 0 ho0 (hQ.colBlocks_conjCol hσ JR i q p _ hao0)]
    exact hF2 i q p

include hPt hPl hPgl hcP hcPg hsec hblkX in
/-- **The sector-blind matrix part of the configured family at an odd leaf through its implementer is keyed at its
multiplicity strand and at the letter pairing the column and the row of its typed `X`, with rank one at that letter**
(`oddLeaf_keyed_cut_impl`), when after the fibres of its coupon map the images under `J` of the left units of the `X`
act as its right units (`hF1`). -/
theorem oddLeaf_hkey_cfg_impl
    (hcPt : ∀ bb x i r s v, letterOps (ActsT ρ) (hQ.cutSlotQ hσ bb) i r s x * Pt x v =
      Pt x v * letterOps (ActsT ρ) (hQ.cutSlotQ hσ bb) i r s x)
    (r₀ : Fin N) (b : Bool) (rr : TagRefs) (lb lc : J₀) (J : UnitImpl Blk B)
    (hF1 : ∀ (i : Blk) (r r' : Fin B),
      Ψ (AK (.oddLeaf r₀ b)) lb lc *
          shapeAt PG (someL σ') (gUnits GG σ' (unitConjF J ML) i r r') (WIK (.oddLeaf r₀ b)) 1 lb lc =
        Ψ (AK (.oddLeaf r₀ b)) lb lc * shapeAt PG (someL σ') (gUnits GG σ' MR i r r') (WIK (.oddLeaf r₀ b)) 1 lb lc)
    (li : ℕ) (vi : ℕ → Fin d) (Li : ℕ → J₀ × J₀)
    (hnz : ∀ o i, (BM) (AK (.oddLeaf r₀ b)) lb lc o i ≠ 0 → WordIn₀ (QPS li vi Li) (WIK (.oddLeaf r₀ b)) i) :
    KeyedBy (fun j => j = 1 ∨ j = 2) (oddLeafPos crd) (fun o i => (BM) (AK (.oddLeaf r₀ b)) lb lc o i)
        (STR (WOK (.oddLeaf r₀ b))) (STR (WIK (.oddLeaf r₀ b))) ∧
      KeysSep (fun j => j = 1 ∨ j = 2) 1 (oddLeafPos crd) (fun o i => (BM) (AK (.oddLeaf r₀ b)) lb lc o i)
        (STR (WOK (.oddLeaf r₀ b))) (STR (WIK (.oddLeaf r₀ b))) := by
  have hX : ActsT ρ (ρ.letter (.odd b)) := Or.inr ⟨b, rfl⟩
  have hwo := oddLeaf_output ρ r₀ b
  have hwi := oddLeaf_input ρ r₀ b
  have hi1 : 1 < (WIK (.oddLeaf r₀ b)).length := by rw [hwi]; simp
  have hai1 : ActsT ρ (WIK (.oddLeaf r₀ b))[1] := by rw [getElem_of_eq' hwi]; exact hX
  refine hQ.oddLeaf_keyed_cut_impl ρ σ' g₀ m₀ rest hσ hlA2 hlX2 gr hrest hrest_tog hline hgrA hgrX hdet Pt crd tg
    hPt blkXv hblkX hcPt (r₀, b) b J hX hwo hwi hi1 hai1 _ (fun i p q => ?_) li vi Li hnz
  refine hQ.cfgBlind_conj_in_ws hσ hlA2 hlX2 roleOf Pr Pg hPl hPgl hcP hcPg Ψ sec hsec Bt hub false true J
    (AK (.oddLeaf r₀ b)) lb lc 1 1 hi1 hi1 hai1 hai1 i i p q q p ?_
  rw [shapeAt_congr PG (someL σ') _ _ _ 1 hi1 (hQ.colBlocks_conjRow hσ J i p q _ hai1)]
  exact hF1 i p q

end CutGaugeQ

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
