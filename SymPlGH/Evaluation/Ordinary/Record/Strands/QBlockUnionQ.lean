module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QCutSwapQ
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Notation

/-!
# The union of the matrix parts of a collected block of type Q and its letters read off where the gate admits

See Lemma 17.27.

Letters read off by one key from a block keyed on the strand lists a gate admits are read off from the block cut down
to those strand lists, under the condition restricted to them, from any block agreeing with it there
(`readOff_gated_keyedOn`); a block whose gate is one at its nonzero entries is its gate times itself
(`eq_gate_mul_of_one`). The union of the matrix parts of a collected block of a grade is the sum of its matrix parts at
the tags of the grade (`qTagBlockU`), and where the law holds the matrix part at the first tag of the configuration is
the sector-blind matrix part of the family at the tags (`qBlockBlk_blind`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Ribbon Strand
open Matrix
open scoped Matrix Kronecker BigOperators

section GatedRead

variable {S O I : Type} {n m : ℕ} {K : Type} [Field K] (κ : K →+* ℂ)
  {cond : S → S → Prop} {pos : Fin m → S → S → Fin n × Fin n} {c : Fin m} {B : O → I → ℂ} {sO : O → S}
  {sI : I → S} {adm : S → S → Prop}

/-- **The value of the letters read off by one key from a block keyed on admitted strand lists at a nonzero entry** is
the preimage of the entry, when no other nonzero entry has its strand lists (`huniq`). -/
theorem posVal_keyLetters_keyedOn
    (hdet : ∀ ys xs ys' xs', cond ys xs → cond ys' xs' → (∀ j, pos j ys xs = pos j ys' xs') → ys = ys' ∧ xs = xs')
    (hpat : ∀ o i, B o i ≠ 0 → cond (sO o) (sI i)) (hkey : KeyedOn (· = c) pos B sO sI adm) {o : O} {i : I}
    (hne : B o i ≠ 0) (huniq : ∀ o' i', B o' i' ≠ 0 → sO o' = sO o → sI i' = sI i → o' = o ∧ i' = i) :
    posVal cond pos (keyLetters κ pos c B sO sI) (sO o) (sI i) = preK κ (B o i) := by
  classical
  unfold posVal
  rw [ite_eq_left (hpat o i hne), Finset.prod_eq_single c]
  · rw [keyLetters, ite_eq_left rfl]
    refine keyMat_apply_of_ne κ hne fun o' i' hne' h1 h2 => ?_
    obtain ⟨o'', i'', hB, hall⟩ := hkey.keep o' i' o i hne' hne fun j hj => by
      obtain rfl : j = c := hj
      exact Prod.ext h1 h2
    have hne'' : B o'' i'' ≠ 0 := fun h0 => hne' (hB.symm.trans h0)
    obtain ⟨hy, hx⟩ := hdet _ _ _ _ (hpat o'' i'' hne'') (hpat o i hne) hall
    obtain ⟨rfl, rfl⟩ := huniq o'' i'' hne'' hy hx
    exact hB.symm
  · intro j _ hjc
    rw [keyLetters, ite_eq_right hjc]
    exact suppMat_apply_of_ne hne
  · intro h
    exact absurd (Finset.mem_univ c) h

open Classical in
/-- **Letters read off by one key from a block keyed where a gate admits are read off from the gated block**: under the
condition restricted to the strand lists the gate admits, from any block `U` agreeing with the block there (`hBU`),
cut down to them, when the condition and the positions determine the strand lists (`hdet`), the nonzero entries satisfy
the condition (`hpat`) and the entries of `U` where the gate admits are images of field elements (`hincl`). -/
theorem readOff_gated_keyedOn (gate : S → S → K) {U : O → I → ℂ}
    (hdet : ∀ ys xs ys' xs', cond ys xs → cond ys' xs' → (∀ j, pos j ys xs = pos j ys' xs') → ys = ys' ∧ xs = xs')
    (hpat : ∀ o i, B o i ≠ 0 → cond (sO o) (sI i))
    (hkey : KeyedOn (· = c) pos B sO sI (fun ys xs => gate ys xs ≠ 0))
    (hBU : ∀ o i, gate (sO o) (sI i) ≠ 0 → B o i = U o i)
    (hincl : ∀ o i, gate (sO o) (sI i) ≠ 0 → ∃ c', κ c' = U o i) :
    ReadOff κ (fun ys xs => cond ys xs ∧ gate ys xs ≠ 0) pos (keyLetters κ pos c B sO sI)
      (fun o i => if gate (sO o) (sI i) = 0 then 0 else U o i) sO sI where
  ex ys xs h := by
    obtain ⟨⟨hc, hg⟩, hj⟩ := posVal_ne_zero_iff.1 h
    obtain ⟨o, i, hne, rfl, rfl⟩ := exists_of_posVal_ne_keyedOn κ hdet hpat hkey hg
      (posVal_ne_zero_iff.2 ⟨hc, hj⟩)
    refine ⟨o, i, ?_, rfl, rfl⟩
    show (if gate (sO o) (sI i) = 0 then 0 else U o i) ≠ 0
    rw [ite_eq_right_of_eq_false _ _ (eq_false hg), ← hBU o i hg]
    exact hne
  val o i hne huniq := by
    have hne' : (if gate (sO o) (sI i) = 0 then 0 else U o i) ≠ 0 := hne
    have hg : gate (sO o) (sI i) ≠ 0 := fun h0 => hne' (ite_eq_left_of_eq_true _ _ (eq_true h0))
    rw [ite_eq_right_of_eq_false _ _ (eq_false hg), ← hBU o i hg] at hne'
    have hp : posVal (fun ys xs => cond ys xs ∧ gate ys xs ≠ 0) pos (keyLetters κ pos c B sO sI) (sO o) (sI i) =
        posVal cond pos (keyLetters κ pos c B sO sI) (sO o) (sI i) := by
      unfold posVal
      simp only [hg, ne_eq, not_false_eq_true, and_true]
    have hu : ∀ o' i', B o' i' ≠ 0 → sO o' = sO o → sI i' = sI i → o' = o ∧ i' = i := fun o' i' h' hy hx => by
      have hg' : gate (sO o') (sI i') ≠ 0 := by rw [hy, hx]; exact hg
      refine huniq o' i' ?_ hy hx
      show (if gate (sO o') (sI i') = 0 then 0 else U o' i') ≠ 0
      rw [ite_eq_right_of_eq_false _ _ (eq_false hg'), ← hBU o' i' hg']
      exact h'
    show κ (posVal (fun ys xs => cond ys xs ∧ gate ys xs ≠ 0) pos (keyLetters κ pos c B sO sI) (sO o) (sI i)) =
      if gate (sO o) (sI i) = 0 then 0 else U o i
    rw [hp, posVal_keyLetters_keyedOn κ hdet hpat hkey hne' hu, hBU o i hg, κ_preK κ (hincl o i hg),
      ite_eq_right_of_eq_false _ _ (eq_false hg)]

/-- **A block whose gate is one at its nonzero entries is its gate times itself.** -/
theorem eq_gate_mul_of_one (M : O → I → ℂ) (gate : S → S → K)
    (h : ∀ o i, M o i ≠ 0 → gate (sO o) (sI i) = 1) (o : O) (i : I) :
    M o i = κ (gate (sO o) (sI i) * 1) * M o i := by
  by_cases hM : M o i = 0
  · rw [hM, mul_zero]
  · rw [h o i hM, mul_one, map_one, one_mul]

end GatedRead

namespace Ribbon

section TagUnion

variable {G : Type} [Monoid G] [DecidableEq G] {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} {d : ℕ} (tagTr : Fin d → G) {J₀ : Type} [MulAction G J₀] {dim₀ : Fin T.letters → ℕ}
  (Bl : List (Fin d) → ∀ a : RefAtom (withReaders T.signature), J₀ → J₀ →
    Matrix (WordIdx dim₀ ((withReaders T.signature).output a.1)) (WordIdx dim₀ ((withReaders T.signature).input a.1)) ℂ)

/-- **The union of the matrix parts of a coupon of a grade** (Lemma 17.27): the sum of its matrix parts at the tags of
the grade, from a label to its step by the grade. -/
def qTagBlockU (c : Fin T.signature.coupons) (l : J₀) (g : G) :
    Matrix (WordIdx dim₀ ((withReaders T.signature).output (Fin.castAdd T.letters c)))
      (WordIdx dim₀ ((withReaders T.signature).input (Fin.castAdd T.letters c))) ℂ :=
  ∑ v ∈ Finset.univ.filter (fun v => tagTr v = g), Bl [v] (Fin.castAdd T.letters c, refs₀) l (g • l)

end TagUnion

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

open CodeLegs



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
  {Gq : Type} [CommGroup Gq] [DecidableEq Gq] (gr : ∀ x (l l' : J₀), R.Idx (.letter (someL σ' x)) l l' → Gq)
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

variable [NeZero d] {Dp : ℕ} {e : Fin d ≃ Fin Dp} [MulAction Gq J₀] (lineR : LineLetter N → Equiv.Perm J₀)
  (Pgt : ∀ x : Fin T.letters, Fin d → Matrix (Fin (pdim PG (someL σ') x)) (Fin (pdim PG (someL σ') x)) ℂ)
  (Fam : List (Fin d) → ∀ a : RefAtom (withReaders T.signature), ∀ b c : J₀,
    Matrix ((PG).Idx (ofList (someL σ') ((withReaders T.signature).output a.1)) b c)
      ((PG).Idx (ofList (someL σ') ((withReaders T.signature).input a.1)) b c) ℂ)
  {S : Set (RefAtom (withReaders T.signature))} {kt : ℕ}
  {legs : RefAtom (withReaders T.signature) → ℕ} {idx : ∀ a, Fin (legs a) → ℕ}
  {Ψt : ∀ a : RefAtom (withReaders T.signature), PIdx Dp (kWord (ι := ι) (legs a)) → ∀ b c : J₀,
    Matrix ((PG).Idx (ofList (someL σ') ((withReaders T.signature).output a.1)) b c)
      ((PG).Idx (ofList (someL σ') ((withReaders T.signature).input a.1)) b c) ℂ}
  (tagTr : Fin d → Gq)
  (hgrPt : ∀ v t, InSupp (Pt (ρ.letter .even) v) t → grT PG (someL σ') gr (ρ.letter .even) t = tagTr v)
  (hshift : ∀ x v s, IsSortT ρ x → InSupp (Pt x v) s →
    (coordLabels PG (someL σ') x s).2 = (tagSteps tagTr v : Equiv.Perm J₀) • (coordLabels PG (someL σ') x s).1)
  (hΨ : ∀ (t : Fin kt → Fin d) (a : RefAtom (withReaders T.signature)), a ∈ S →
    Ψt a (tagPointAt ι e t (idx a)) =
      cfgFamily ρ roleOf PG (someL σ') (ptAt PG (someL σ') Pt (List.ofFn t)) (ptAt PG (someL σ') Pgt (List.ofFn t))
        (Fam (List.ofFn t)) a)
  (hFc : ∀ (z z' : List (Fin d)) (c : Fin T.signature.coupons) (r r' : TagRefs),
    Fam z (Fin.castAdd T.letters c, r) = Fam z' (Fin.castAdd T.letters c, r'))
  (hinj : ∀ k, roleOf (ρ.coupon k) = k)
  (hPlz : ∀ z x t s s', ptAt PG (someL σ') Pt z x t s s' ≠ 0 →
    coordLabels PG (someL σ') x s = coordLabels PG (someL σ') x s')
  (hPglz : ∀ z x t s s', ptAt PG (someL σ') Pgt z x t s s' ≠ 0 →
    coordLabels PG (someL σ') x s = coordLabels PG (someL σ') x s')
  (hcPz : ∀ z b i r s x t, letterOps (ActsT ρ) (hQ.cutSlotQ hσ b) i r s x * ptAt PG (someL σ') Pt z x t =
    ptAt PG (someL σ') Pt z x t * letterOps (ActsT ρ) (hQ.cutSlotQ hσ b) i r s x)
  (hcPgz : ∀ z b i r s x t, letterOps (ActsT ρ) (hQ.cutSlotQ hσ b) i r s x * ptAt PG (someL σ') Pgt z x t =
    ptAt PG (someL σ') Pgt z x t * letterOps (ActsT ρ) (hQ.cutSlotQ hσ b) i r s x)
  (Btz : List (Fin d) → ∀ a : RefAtom (withReaders T.signature), J₀ → J₀ → Fin 2 →
    Matrix (WordIdx (hQ.qCoordsQ ρ σ' hlA2 hlX2 hσ).μx ((withReaders T.signature).output a.1))
      (WordIdx (hQ.qCoordsQ ρ σ' hlA2 hlX2 hσ).μx ((withReaders T.signature).input a.1)) ℂ)
  (τz : List (Fin d) → ∀ a : RefAtom (withReaders T.signature), J₀ → J₀ →
    WordIdx (hQ.qCoordsQ ρ σ' hlA2 hlX2 hσ).dim₀ ((withReaders T.signature).output a.1) →
      WordIdx (hQ.qCoordsQ ρ σ' hlA2 hlX2 hσ).dim₀ ((withReaders T.signature).input a.1) → Fin 2)
  (κ : Lp.K →+* ℂ) (par : Fin sd → ZMod 2)
  (swapU : ∀ ℓ ℓ' : LineLetter N, J₀ → Gq →
    QAtomBlock (hQ.qCoordsQ ρ σ' hlA2 hlX2 hσ).dim₀ (Fin.castAdd T.letters (ρ.coupon (.swap ℓ ℓ'))))
  (blockU : ∀ c : Fin T.signature.coupons, J₀ → Gq →
    QAtomBlock (hQ.qCoordsQ ρ σ' hlA2 hlX2 hσ).dim₀ (Fin.castAdd T.letters c))
  (lineIdx : LineLetter N → J₀ → Fin (qCodeN σ' P G' Blk B K) × Fin (qCodeN σ' P G' Blk B K))
  (Btc : ∀ a : RefAtom (withReaders T.signature), J₀ → J₀ → Fin 2 →
    Matrix (WordIdx (hQ.qCoordsQ ρ σ' hlA2 hlX2 hσ).μx ((withReaders T.signature).output a.1))
      (WordIdx (hQ.qCoordsQ ρ σ' hlA2 hlX2 hσ).μx ((withReaders T.signature).input a.1)) ℂ)

open scoped Notation.QCQ_strands Notation.LKG Notation.TWc Notation.STRf Notation.LFt Notation.CFt Notation.KBc_2 Notation.CFG
  Notation.AT Notation.WOB_WIB

include hinj in
/-- **The configured family of a collected block reads only the first tag of the list.** -/
theorem cfgFamily_block_first (w : W) (z z' : List (Fin d)) (hz : z.getD 0 0 = z'.getD 0 0)
    (hFz : Fam z (AT (.block w) refs₀) = Fam z' (AT (.block w) refs₀)) :
    cfgFamily ρ roleOf PG (someL σ') (ptAt PG (someL σ') Pt z) (ptAt PG (someL σ') Pgt z) (Fam z)
        (AT (.block w) refs₀) =
      cfgFamily ρ roleOf PG (someL σ') (ptAt PG (someL σ') Pt z') (ptAt PG (someL σ') Pgt z') (Fam z')
        (AT (.block w) refs₀) := by
  have hin : inProj roleOf PG (someL σ') (ptAt PG (someL σ') Pt z) (ptAt PG (someL σ') Pgt z) (AT (.block w) refs₀) =
      inProj roleOf PG (someL σ') (ptAt PG (someL σ') Pt z') (ptAt PG (someL σ') Pgt z') (AT (.block w) refs₀) := by
    simp only [inProj, Fin.addCases_left, hinj]
    show portProj (ptAt PG (someL σ') Pgt z) (portReaders (W := W) (CompiledRole.block (N := N) w).input)
        (refIdxTag refs₀) =
      portProj (ptAt PG (someL σ') Pgt z') (portReaders (W := W) (CompiledRole.block (N := N) w).input)
        (refIdxTag refs₀)
    rw [show portReaders (W := W) (CompiledRole.block (N := N) w).input = [⟨0, .read .even⟩] from rfl,
      portProj_singleton, portProj_singleton]
    congr 1
    funext x
    exact congrArg (Pgt x) hz
  have hout : outProj ρ roleOf PG (someL σ') (ptAt PG (someL σ') Pt z) (ptAt PG (someL σ') Pgt z)
      (AT (.block w) refs₀) =
      outProj ρ roleOf PG (someL σ') (ptAt PG (someL σ') Pt z') (ptAt PG (someL σ') Pgt z') (AT (.block w) refs₀) := by
    simp only [outProj, Fin.addCases_left, hinj]
    rfl
  funext b c
  simp only [cfgFamily, projFamily]
  rw [hin, hout, hFz]

include hΨ hFc hinj in
/-- **Where the law holds the matrix part of a collected block at the first tag of the configuration is the
sector-blind matrix part of its family at the tags**, from the label to its step by the transition of the tag, when the
bit matrices and the twists at the tags are those at the first tag (the configured family of a collected block reads
only its first tag). -/
theorem qBlockBlk_blind (w : W) (refs : TagRefs) (h : AT (.block w) refs ∈ S) (t : Fin kt → Fin d)
    (p : Path J₀ (WIB w)) (q : Path J₀ (WOB w))
    (hlaw : fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) (AT (.block w) refs) p = some q)
    (hBt : Btc (AT (.block w) refs) (p 0) (p (Fin.last _)) =
      Btz [(CFG t refs).1] (AT (.block w) refs₀) (p 0) (p (Fin.last _)))
    (hτ : TWc (AT (.block w) refs) (p 0) (p (Fin.last _)) =
      τz [(CFG t refs).1] (AT (.block w) refs₀) (p 0) (p (Fin.last _))) :
    qBlindBl ρ roleOf PG σ' Pt Pgt Fam LKG Btz τz [(CFG t refs).1] (AT (.block w) refs₀) (p 0)
        (tagTr (CFG t refs).1 • p 0) =
      blindM (LFt t) Btc TWc (AT (.block w) refs) (p 0) (p (Fin.last _)) := by
  have hend : p (Fin.last _) = tagTr (CFG t refs).1 • p 0 :=
    (last_eq_endOfP ρ roleOf tagTr lineR hinj (.block w) rfl _ refs p q hlaw).trans
      (endOfP_block ρ tagTr lineR w _ _)
  have hF : liveFam (fullCoords PG (someL σ')) LKG
      (kronFam PG (someL σ') (inp := fun a : RefAtom (withReaders T.signature) => (withReaders T.signature).input a.1)
        (out := fun a : RefAtom (withReaders T.signature) => (withReaders T.signature).output a.1)
        (cfgFamily ρ roleOf PG (someL σ') (ptAt PG (someL σ') Pt [(CFG t refs).1])
          (ptAt PG (someL σ') Pgt [(CFG t refs).1]) (Fam [(CFG t refs).1])))
        (AT (.block w) refs₀) (p 0) (p (Fin.last _)) =
      (LFt t) (AT (.block w) refs) (p 0) (p (Fin.last _)) := by
    ext j i
    unfold liveFam kronFam
    dsimp only
    rw [hΨ t _ h, cfgFamily_canon ρ roleOf PG (someL σ') Pt Pgt Fam hFc (ρ.coupon (.block w)) (List.ofFn t) refs,
      cfgFamily_block_first (hQ := hQ) (ρ := ρ) (σ' := σ') (roleOf := roleOf) (Pt := Pt) (Pgt := Pgt) (Fam := Fam)
        (hinj := hinj) w [(CFG t refs).1] (cfgList (CFG t refs)) rfl (hFc _ _ _ refs₀ refs₀)]
  rw [← hend]
  unfold qBlindBl blindM
  rw [hF, hBt, hτ]

end CutGaugeQ

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
