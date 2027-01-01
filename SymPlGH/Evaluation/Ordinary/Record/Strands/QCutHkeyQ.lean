module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QCutKeyedQ
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QCfgBlindLaws
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Notation

/-!
# The keyed sector-blind matrix parts of the configured family of type Q at the cut

See Lemma 17.27.

The sector-blind matrix part of the configured family at an atom of a role carries the units of the slots as the
fibres of its coupon map carry the units of the gauge (`cfgBlind_comm`, `cfgBlind_out`), so with its nonzero entries in
the sets of the ports it is keyed with the strand lists of its matrix parts (`copy_hkey_cfg`, …): the hypotheses `hkey`
of the letters read off the guarded roles at the configurations of the tags.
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

include hPt hPl hPgl hcP hcPg hsec in
/-- **The sector-blind matrix part of a copy of the configured family is keyed at its row letter** when the fibres of
its coupon map carry the column units of its letter from the input to the second output (`hF1`) and the units of the
two outputs alike (`hF2`), and its nonzero entries lie in the sets of the ports (`hnz`). -/
theorem copy_hkey_cfg (rr : TagRefs) (b c : J₀)
    (hF1 : ∀ (i : Blk) (r r' : Fin B),
      shapeAt PG (someL σ') (unitQ (ML := ML) (MR := MR) GG true i r r') WOC 1 b c * Ψ AC b c =
        Ψ AC b c * shapeAt PG (someL σ') (unitQ (ML := ML) (MR := MR) GG true i r r') WIC 0 b c)
    (hF2 : ∀ (i : Blk) (r r' : Fin B),
      shapeAt PG (someL σ') (unitQ (ML := ML) (MR := MR) GG true i r' r) WOC 0 b c * Ψ AC b c =
        shapeAt PG (someL σ') (unitQ (ML := ML) (MR := MR) GG false i r r') WOC 1 b c * Ψ AC b c)
    (lo li : ℕ) (vo vi : ℕ → Fin d) (Lo Li : ℕ → J₀ × J₀)
    (hnz : ∀ o i, (BM) AC b c o i ≠ 0 → WordIn₀ (QPS lo vo Lo) WOC o ∧ WordIn₀ (QPS li vi Li) WIC i) :
    KeyedBy (· = 0) (copyPos crd) (fun o i => (BM) AC b c o i) (STR WOC) (STR WIC) := by
  have hA : ActsT ρ (ρ.letter .even) := Or.inl rfl
  have hwo := copy_output ρ (ρ.coupon .copy) rfl
  have hwi := copy_input ρ (ρ.coupon .copy) rfl
  have ho0 : 0 < (WOC).length := by rw [hwo]; simp
  have ho1 : 1 < (WOC).length := by rw [hwo]; simp
  have hi0 : 0 < (WIC).length := by rw [hwi]; simp
  have hao0 : ActsT ρ (WOC)[0] := by rw [getElem_of_eq' hwo]; exact hA
  have hao1 : ActsT ρ (WOC)[1] := by rw [getElem_of_eq' hwo]; exact hA
  have hai0 : ActsT ρ (WIC)[0] := by rw [getElem_of_eq' hwi]; exact hA
  exact hQ.copy_keyed_cut ρ σ' g₀ m₀ rest hσ hlA2 hlX2 gr hrest hrest_tog hline hgrA hgrX hdet Pt crd tg hPt hA hwo hwi
    _ (fun i r r' => hQ.cfgBlind_comm hσ hlA2 hlX2 roleOf Pr Pg hPl hPgl hcP hcPg Ψ sec hsec Bt hub true true AC b c 1 0
      ho1 hi0 hao1 hai0 i r r' (hF1 i r r'))
    (fun i r r' => hQ.cfgBlind_out hσ hlA2 hlX2 roleOf Pr Pg hPl hPgl hcP hcPg Ψ sec hsec Bt hub true false AC b c 0 1
      ho0 ho1 hao0 hao1 i r' r r r' (hF2 i r r'))
    lo li vo vi Lo Li hnz

include hPt hPl hPgl hcP hcPg hsec hblkX in
/-- **The sector-blind matrix part of the configured family at a split is keyed** (`split_keyed_cut`) when the fibres of
its coupon map carry the units of the gauge as a split does (`hF…`) and its nonzero entries lie in the sets of the
ports (`hnz`). -/
theorem split_hkey_cfg (b : Bool) (rr : TagRefs) (lb lc : J₀)
    (hF1 : ∀ (i : Blk) (r r' : Fin B), shapeAt PG (someL σ') (UQ false i r r') (WOK (.split b)) 0 lb lc * Ψ (AK (.split
      b)) lb lc =
      Ψ (AK (.split b)) lb lc * shapeAt PG (someL σ') (UQ false i r r') (WIK (.split b)) 0 lb lc)
    (hF2 : ∀ (i : Blk) (r r' : Fin B), shapeAt PG (someL σ') (UQ true i r r') (WOK (.split b)) 1 lb lc * Ψ (AK (.split
      b)) lb lc =
      Ψ (AK (.split b)) lb lc * shapeAt PG (someL σ') (UQ true i r r') (WIK (.split b)) 0 lb lc)
    (hF3 : ∀ (i : Blk) (r r' : Fin B), shapeAt PG (someL σ') (UQ true i r' r) (WOK (.split b)) 0 lb lc * Ψ (AK (.split
      b)) lb lc =
      shapeAt PG (someL σ') (UQ false i r r') (WOK (.split b)) 1 lb lc * Ψ (AK (.split b)) lb lc)
    (lo li : ℕ) (vo vi : ℕ → Fin d) (Lo Li : ℕ → J₀ × J₀)
    (hnz : ∀ o i, (BM) (AK (.split b)) lb lc o i ≠ 0 → WordIn₀ (QPS lo vo Lo) (WOK (.split b)) o ∧ WordIn₀ (QPS li vi
      Li) (WIK (.split b)) i) :
    KeyedBy (· = if b then 2 else 1) (splitPos crd) (fun o i => (BM) (AK (.split b)) lb lc o i) (STR (WOK (.split b)))
      (STR (WIK (.split b))) := by
  have hX : ActsT ρ (ρ.letter (.odd b)) := Or.inr ⟨b, rfl⟩
  have hA : ActsT ρ (ρ.letter .even) := Or.inl rfl
  have hwo := split_output ρ b
  have hwi := split_input ρ b
  have ho0 : 0 < (WOK (.split b)).length := by rw [hwo]; simp
  have hao0 : ActsT ρ (WOK (.split b))[0] := by rw [getElem_of_eq' hwo]; exact hX
  have ho1 : 1 < (WOK (.split b)).length := by rw [hwo]; simp
  have hao1 : ActsT ρ (WOK (.split b))[1] := by rw [getElem_of_eq' hwo]; exact hA
  have hi0 : 0 < (WIK (.split b)).length := by rw [hwi]; simp
  have hai0 : ActsT ρ (WIK (.split b))[0] := by rw [getElem_of_eq' hwi]; exact hX
  exact hQ.split_keyed_cut ρ σ' g₀ m₀ rest hσ hlA2 hlX2 gr hrest hrest_tog hline hgrA hgrX hdet Pt crd tg hPt blkXv
      hblkX b hX hA
    hwo hwi _
    (fun i r r' => hQ.cfgBlind_comm hσ hlA2 hlX2 roleOf Pr Pg hPl hPgl hcP hcPg Ψ sec hsec Bt hub false false (AK
      (.split b)) lb lc 0 0
      ho0 hi0 hao0 hai0 i r r' (hF1 i r r'))
    (fun i r r' => hQ.cfgBlind_comm hσ hlA2 hlX2 roleOf Pr Pg hPl hPgl hcP hcPg Ψ sec hsec Bt hub true true (AK (.split
      b)) lb lc 1 0
      ho1 hi0 hao1 hai0 i r r' (hF2 i r r'))
    (fun i r r' => hQ.cfgBlind_out hσ hlA2 hlX2 roleOf Pr Pg hPl hPgl hcP hcPg Ψ sec hsec Bt hub true false (AK (.split
      b)) lb lc 0 1
      ho0 ho1 hao0 hao1 i r' r r r' (hF3 i r r'))
    lo li vo vi Lo Li hnz

include hPt hPl hPgl hcP hcPg hsec hblkX in
/-- **The sector-blind matrix part of the configured family at a cup is keyed** (`cup_keyed_cut`) when the fibres of
its coupon map carry the units of the gauge as a cup does (`hF…`) and its nonzero entries lie in the sets of the
ports (`hnz`). -/
theorem cup_hkey_cfg (b : Bool) (rr : TagRefs) (lb lc : J₀)
    (hF1 : ∀ (i : Blk) (r r' : Fin B), shapeAt PG (someL σ') (UQ false i r r') (WOK (.cup b)) 0 lb lc * Ψ (AK (.cup b))
      lb lc =
      Ψ (AK (.cup b)) lb lc * shapeAt PG (someL σ') (UQ false i r r') (WIK (.cup b)) 0 lb lc)
    (hF2 : ∀ (i : Blk) (r r' : Fin B), shapeAt PG (someL σ') (UQ true i r r') (WOK (.cup b)) 1 lb lc * Ψ (AK (.cup b))
      lb lc =
      Ψ (AK (.cup b)) lb lc * shapeAt PG (someL σ') (UQ true i r r') (WIK (.cup b)) 0 lb lc)
    (hF3 : ∀ (i : Blk) (r r' : Fin B), shapeAt PG (someL σ') (UQ true i r' r) (WOK (.cup b)) 0 lb lc * Ψ (AK (.cup b))
      lb lc =
      shapeAt PG (someL σ') (UQ false i r r') (WOK (.cup b)) 1 lb lc * Ψ (AK (.cup b)) lb lc)
    (lo li : ℕ) (vo vi : ℕ → Fin d) (Lo Li : ℕ → J₀ × J₀)
    (hnz : ∀ o i, (BM) (AK (.cup b)) lb lc o i ≠ 0 → WordIn₀ (QPS lo vo Lo) (WOK (.cup b)) o ∧ WordIn₀ (QPS li vi Li)
      (WIK (.cup b)) i) :
    KeyedBy (· = if b then 3 else 2) (cupPos crd) (fun o i => (BM) (AK (.cup b)) lb lc o i) (STR (WOK (.cup b))) (STR
      (WIK (.cup b))) := by
  have hX : ActsT ρ (ρ.letter (.odd b)) := Or.inr ⟨b, rfl⟩
  have hY : ActsT ρ (ρ.letter (.odd (!b))) := Or.inr ⟨!b, rfl⟩
  have hA : ActsT ρ (ρ.letter .even) := Or.inl rfl
  have hwo := cup_output ρ b
  have hwi := cup_input ρ b
  have ho0 : 0 < (WOK (.cup b)).length := by rw [hwo]; simp
  have hao0 : ActsT ρ (WOK (.cup b))[0] := by rw [getElem_of_eq' hwo]; exact hX
  have ho1 : 1 < (WOK (.cup b)).length := by rw [hwo]; simp
  have hao1 : ActsT ρ (WOK (.cup b))[1] := by rw [getElem_of_eq' hwo]; exact hY
  have hi0 : 0 < (WIK (.cup b)).length := by rw [hwi]; simp
  have hai0 : ActsT ρ (WIK (.cup b))[0] := by rw [getElem_of_eq' hwi]; exact hA
  exact hQ.cup_keyed_cut ρ σ' g₀ m₀ rest hσ hlA2 hlX2 gr hrest hrest_tog hline hgrA hgrX hdet Pt crd tg hPt blkXv
      hblkX b hX hY hA
    hwo hwi _
    (fun i r r' => hQ.cfgBlind_comm hσ hlA2 hlX2 roleOf Pr Pg hPl hPgl hcP hcPg Ψ sec hsec Bt hub false false (AK (.cup
      b)) lb lc 0 0
      ho0 hi0 hao0 hai0 i r r' (hF1 i r r'))
    (fun i r r' => hQ.cfgBlind_comm hσ hlA2 hlX2 roleOf Pr Pg hPl hPgl hcP hcPg Ψ sec hsec Bt hub true true (AK (.cup
      b)) lb lc 1 0
      ho1 hi0 hao1 hai0 i r r' (hF2 i r r'))
    (fun i r r' => hQ.cfgBlind_out hσ hlA2 hlX2 roleOf Pr Pg hPl hPgl hcP hcPg Ψ sec hsec Bt hub true false (AK (.cup
      b)) lb lc 0 1
      ho0 ho1 hao0 hao1 i r' r r r' (hF3 i r r'))
    lo li vo vi Lo Li hnz

include hPt hPl hPgl hcP hcPg hsec hblkX in
/-- **The sector-blind matrix part of the configured family at a cap is keyed** (`cap_keyed_cut`) when the fibres of
its coupon map carry the units of the gauge as a cap does (`hF…`) and its nonzero entries lie in the sets of the
ports (`hnz`). -/
theorem cap_hkey_cfg (b : Bool) (rr : TagRefs) (lb lc : J₀)
    (hF1 : ∀ (i : Blk) (r r' : Fin B), Ψ (AK (.cap b)) lb lc * shapeAt PG (someL σ') (UQ false i r r') (WIK (.cap b)) 1
      lb lc =
      Ψ (AK (.cap b)) lb lc * shapeAt PG (someL σ') (UQ true i r' r) (WIK (.cap b)) 0 lb lc)
    (hF2 : ∀ (i : Blk) (r r' : Fin B), Ψ (AK (.cap b)) lb lc * shapeAt PG (someL σ') (UQ false i r r') (WIK (.cap b)) 0
      lb lc =
      Ψ (AK (.cap b)) lb lc * shapeAt PG (someL σ') (UQ true i r' r) (WIK (.cap b)) 1 lb lc)
    (li : ℕ) (vi : ℕ → Fin d) (Li : ℕ → J₀ × J₀) (hnz : ∀ o i, (BM) (AK (.cap b)) lb lc o i ≠ 0 → WordIn₀ (QPS li vi Li)
      (WIK (.cap b)) i) :
    KeyedBy (· = if b then 1 else 2) (capPos crd) (fun o i => (BM) (AK (.cap b)) lb lc o i) (STR (WOK (.cap b))) (STR
      (WIK (.cap b))) := by
  have hX : ActsT ρ (ρ.letter (.odd b)) := Or.inr ⟨b, rfl⟩
  have hY : ActsT ρ (ρ.letter (.odd (!b))) := Or.inr ⟨!b, rfl⟩
  have hwo := cap_output ρ b
  have hwi := cap_input ρ b
  have hi0 : 0 < (WIK (.cap b)).length := by rw [hwi]; simp
  have hai0 : ActsT ρ (WIK (.cap b))[0] := by rw [getElem_of_eq' hwi]; exact hX
  have hi1 : 1 < (WIK (.cap b)).length := by rw [hwi]; simp
  have hai1 : ActsT ρ (WIK (.cap b))[1] := by rw [getElem_of_eq' hwi]; exact hY
  exact hQ.cap_keyed_cut ρ σ' g₀ m₀ rest hσ hlA2 hlX2 gr hrest hrest_tog hline hgrA hgrX hdet Pt crd tg hPt blkXv
      hblkX b hX hY hwo
    hwi _
    (fun i r r' => hQ.cfgBlind_in hσ hlA2 hlX2 roleOf Pr Pg hPl hPgl hcP hcPg Ψ sec hsec Bt hub false true (AK (.cap b))
      lb lc 1 0
      hi1 hi0 hai1 hai0 i r r' r' r (hF1 i r r'))
    (fun i r r' => hQ.cfgBlind_in hσ hlA2 hlX2 roleOf Pr Pg hPl hPgl hcP hcPg Ψ sec hsec Bt hub false true (AK (.cap b))
      lb lc 0 1
      hi0 hi1 hai0 hai1 i r r' r' r (hF2 i r r'))
    li vi Li hnz

end CutGaugeQ

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
