module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QCupRelValue
public import SymPlGH.Evaluation.Ordinary.Record.Q.QCmpCupsEps
public import SymPlGH.Evaluation.Ordinary.Record.Strands.PureCupFramesW

@[expose] public section

attribute [local simp] Function.swap

/-!
# The comparison of a type Q record with the signed relaxed cups

Lemma 17.27 (the cup of `A` is the coproduct of a unit), Section 17 (the frames of a letter at a pair of labels
project onto its support), Lemma 17.27 (on the corners of `A` the sign `(-1)^{σ c}` of the corner twist), Lemma 17.26.

The signed pure cup of a letter (`qPureCupRW`: the pure cup with the weight `w` of its output coordinates) is the
signed relaxed cup (`qRelCupS`: the relaxed cup times `diag((-1)^{ε c})` with the sector `εS` of the strand coordinate
of the letter leg) times the indicator of the letter coordinates in the support, when the weight is that sign on the
supported coordinates (`hwS`, `qPureCupRW_eq_ite`); the signed relaxed cup is determined by its dual leg
(`qRelCupS_det`). So the labelled four-copy expression has the same labelled evaluation with the signed pure and with
the signed relaxed cups at every exterior label (`lvalB_qCmpExpr_relCupS`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Odd.Record Strand LabelProp
open Matrix
open scoped Matrix BigOperators Kronecker

namespace Ribbon

open SymPlGH.Decision.Spaces Word CodeLegs SymPlGH.Evaluation.Ordinary

/-! ## The signed pure cups and the signed relaxed cups -/

section RelCupsW

variable {N : ℕ} [NeZero N] {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables L} (ρ : CompiledRoles T N W) [NeZero T.letters] {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {sd : ℕ} [NeZero sd] {s : Fin T.letters → ℕ} (hsd : ∀ y, s (ρ.letter (CompiledLetter.dualL y)) = s (ρ.letter y))
  {μ : Fin T.letters → ℕ} (hμ : ∀ x, μ x ≤ 2)
  {dQ : Fin T.letters → ℕ} (spS : ∀ x, Fin (dQ x) ≃ Fin (sd ^ s x) × Fin (μ x))
  {G : Type} [_root_.Group G] [DecidableEq G] {k : ℕ} (crd : G × Fin k ↪ Fin sd)
  (spQ : ∀ x (_ _ : J₀), G → (Fin (s x) → Fin (k * 2)) → Prop)
  (hspQ : ∀ x l l' g ιQ, spQ x l l' g ιQ → ∃ (ι : Fin (s x) → Fin k) (b : Fin (μ x)),
    ιQ = fun j => finProdFinEquiv (ι j, (⟨b.val, b.isLt.trans_le (hμ x)⟩ : Fin 2)))
  {K : Type} [Field K]
  (w : ∀ (x : CompiledLetter N) (_ _ : J₀),
    WordIdx (strandDim (d := sd * 2) s) [ρ.letter (CompiledLetter.dualL x), ρ.letter x] → K)
  (εS : ∀ y (_ _ : J₀), Fin (sd ^ s y) → Fin 2)
  (hwS : ∀ x (l m : J₀) (d : Fin (dQ (ρ.letter (CompiledLetter.dualL x)))) (e : Fin (dQ (ρ.letter x))),
    grSuppOn (qCrd crd) s spQ (ρ.letter x) m l (qBitEmbK hμ spS _ e) →
    (spS _ d).1 = relPartner ρ hsd crd x (spS _ e).1 ∧ (spS _ d).2.val = (spS _ e).2.val →
    w x l m (padWordEmb (qBitEmbK hμ spS) _ (d, e, ())) =
      if εS (ρ.letter x) m l (spS _ e).1 = 1 ∧ (spS _ e).2.val = 1 then -1 else 1)

/-- **The signed pure cups of type Q restricted to the embedded coordinates.** -/
def qPureCupRW (x : CompiledLetter N) (l m : J₀) :
    Matrix (WordIdx dQ [ρ.letter (CompiledLetter.dualL x), ρ.letter x]) (WordIdx dQ ([] : List (Fin T.letters))) K :=
  fun j₀ i₀ => pureCupMatLW ρ s hsd spQ (qCrd crd) w x l m
    (padWordEmb (qBitEmbK hμ spS) _ j₀) (padWordEmb (qBitEmbK hμ spS) _ i₀)

/-- The entries of the pure cup read on words. -/
theorem qPureCupRW_apply (x : CompiledLetter N) (l m : J₀)
    (j₀ : WordIdx dQ [ρ.letter (CompiledLetter.dualL x), ρ.letter x]) (i₀ : WordIdx dQ ([] : List (Fin T.letters))) :
    qPureCupRW ρ hsd hμ spS crd spQ w x l m j₀ i₀ =
      w x l m (padWordEmb (qBitEmbK hμ spS) _ j₀) * qPureCupR ρ hsd hμ spS crd spQ (K := K) x l m j₀ i₀ :=
  rfl

open Classical in
include hspQ hwS in
/-- **The signed pure cup of type Q is the signed relaxed cup times the indicator of the letter coordinates in the
support** of the letter at the labels of its leg, when the supports are dual on the reversed wire and the weight is
the sign of the sector on the supported coordinates. -/
theorem qPureCupRW_eq_ite (hs : ∀ x, 0 < s x)
    (hspDual : ∀ x (m l : J₀) (h : G) (ι' : Fin (s (ρ.letter x)) → Fin (k * 2)),
      spQ (ρ.letter x) m l h ι' → spQ (ρ.letter (CompiledLetter.dualL x)) l m h⁻¹ (ι' ∘ cupRevIdx ρ s hsd x))
    (x : CompiledLetter N) (l m : J₀) (d : Fin (dQ (ρ.letter (CompiledLetter.dualL x)))) (e : Fin (dQ (ρ.letter x))) :
    qPureCupRW ρ hsd hμ spS crd spQ w x l m (d, e, ()) () =
      if grSuppOn (qCrd crd) s spQ (ρ.letter x) m l (qBitEmbK hμ spS _ e) then
        qRelCupS ρ hsd μ spS crd (K := K) εS x l m (d, e, ()) () else 0 := by
  rw [qPureCupRW_apply, qPureCupR_eq_ite ρ hsd hμ spS crd spQ hspQ hs hspDual x l m d e]
  split_ifs with hS
  · by_cases hR : (spS _ d).1 = relPartner ρ hsd crd x (spS _ e).1 ∧ (spS _ d).2.val = (spS _ e).2.val
    · rw [hwS x l m d e hS hR]
      simp [qRelCup, qRelCupS, hR]
    · simp [qRelCup, qRelCupS, hR]
  · exact mul_zero _

/-- **The signed relaxed cup is determined by its dual leg.** -/
theorem qRelCupS_det (x : CompiledLetter N) (l m l' m' : J₀) (d : Fin (dQ (ρ.letter (CompiledLetter.dualL x))))
    (e e' : Fin (dQ (ρ.letter x))) (h : qRelCupS ρ hsd μ spS crd (K := K) εS x l m (d, e, ()) () ≠ 0)
    (h' : qRelCupS ρ hsd μ spS crd (K := K) εS x l' m' (d, e', ()) () ≠ 0) : e = e' := by
  classical
  have key : ∀ (e : Fin (dQ (ρ.letter x))) (l m : J₀),
      qRelCupS ρ hsd μ spS crd (K := K) εS x l m (d, e, ()) () ≠ 0 →
        qRelCup ρ hsd spS crd (K := K) x l m (d, e, ()) () ≠ 0 := by
    intro e l m h h0
    apply h
    by_cases hc : (spS _ d).1 = relPartner ρ hsd crd x (spS _ e).1 ∧ (spS _ d).2.val = (spS _ e).2.val
    · simp [qRelCup, hc] at h0
    · simp [qRelCupS, hc]
  exact qRelCup_det ρ hsd spS crd _ _ _ _ _ d e e' (key e l m h) (key e' l' m' h')

end RelCupsW

/-! ## The comparison with the signed relaxed cups -/

section ComparisonW

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {Gt : Type} [CommGroup Gt] [DecidableEq Gt] {N : ℕ} [NeZero N] {W : Type}
  {L : PlanarCounting.Statement.ExactFieldPresentation} {Tb : TypedRecordTables L} (ρ : CompiledRoles Tb N W)
  (roleOf : Fin Tb.signature.coupons → CompiledRole N W) (hinj : ∀ k, roleOf (ρ.coupon k) = k) [NeZero Tb.letters]
  {D : ℕ} [NeZero D] (tagTr : Fin D → Gt)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction Gt J₀] (lineR : LineLetter N → Equiv.Perm J₀)
  {ι : Type} {F : Alphabet (Option ι)} {line neutral evenSort : Option ι → Prop}
  {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)} {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader}
  {Dp : ℕ} {Cf : CodeFibre Φ Dp} {σ' : Fin Tb.letters → ι} {P : SymPlGH.Statement.Presentation D} {κ : P.K →+* ℂ}
  {e : Fin D ≃ Fin Dp} {sd : ℕ} [NeZero sd] {s : Fin Tb.letters → ℕ}
  (hsd : ∀ y, s (ρ.letter (CompiledLetter.dualL y)) = s (ρ.letter y)) (hpos : ∀ x, 0 < s x)
  {μ : Fin Tb.letters → ℕ} (hμ : ∀ x, μ x ≤ 2)
  {dQ : Fin Tb.letters → ℕ} (spS : ∀ x, Fin (dQ x) ≃ Fin (sd ^ s x) × Fin (μ x))
  {G : Type} [_root_.Group G] [DecidableEq G] {k : ℕ} (crd : G × Fin k ↪ Fin sd)
  (spQ : ∀ x (_ _ : J₀), G → (Fin (s x) → Fin (k * 2)) → Prop)
  (hspQ : ∀ x l l' g ιQ, spQ x l l' g ιQ → ∃ (ι : Fin (s x) → Fin k) (b : Fin (μ x)),
    ιQ = fun j => finProdFinEquiv (ι j, (⟨b.val, b.isLt.trans_le (hμ x)⟩ : Fin 2)))
  (hspDual : ∀ x (m l : J₀) (h : G) (ι' : Fin (s (ρ.letter x)) → Fin (k * 2)),
    spQ (ρ.letter x) m l h ι' → spQ (ρ.letter (CompiledLetter.dualL x)) l m h⁻¹ (ι' ∘ cupRevIdx ρ s hsd x))
  (w : ∀ (x : CompiledLetter N) (_ _ : J₀),
    WordIdx (strandDim (d := sd * 2) s) [ρ.letter (CompiledLetter.dualL x), ρ.letter x] → P.K)
  (εS : ∀ y (_ _ : J₀), Fin (sd ^ s y) → Fin 2)
  (hwS : ∀ x (l m : J₀) (d : Fin (dQ (ρ.letter (CompiledLetter.dualL x)))) (e : Fin (dQ (ρ.letter x))),
    grSuppOn (qCrd crd) s spQ (ρ.letter x) m l (qBitEmbK hμ spS _ e) →
    (spS _ d).1 = relPartner ρ hsd crd x (spS _ e).1 ∧ (spS _ d).2.val = (spS _ e).2.val →
    w x l m (padWordEmb (qBitEmbK hμ spS) _ (d, e, ())) =
      if εS (ρ.letter x) m l (spS _ e).1 = 1 ∧ (spS _ e).2.val = 1 then -1 else 1)
  {kt : ℕ}
  (Bf : (Fin kt → Fin D) → ∀ a : RefAtom (withReaders Tb.signature),
    Path J₀ ((withReaders Tb.signature).input a.1) → Path J₀ ((withReaders Tb.signature).output a.1) →
    Matrix (WordIdx dQ ((withReaders Tb.signature).output a.1)) (WordIdx dQ ((withReaders Tb.signature).input a.1))
      P.K)
  (hsupp : ∀ t a p q, q 0 = p 0 → q (Fin.last _) = p (Fin.last _) →
      fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) a p ≠ some q →
    Bf t a p q = 0)
  (hBflag : ∀ t k (r r' : TagRefs),
    refConfig (List.ofFn t, List.ofFn t) r = refConfig (List.ofFn t, List.ofFn t) r' → Bf t (k, r) = Bf t (k, r'))
  (σ : P.K →+* P.K) (hσ : ∀ z, σ (σ z) = z) (cfg : ConfigRule N W)

include hpos hspQ hspDual hwS in
/-- **A rotation has the same value with the signed pure and with the signed relaxed cups** at the local matrices of
an exterior
label, when the cups and caps have their blocks at the labels of a walk as local matrices and the rotated state, with
the same value in both, vanishes off the supports of its legs at the labels of the walk. -/
theorem value_qRotE_relCupS (a b : Fin kt → Fin D) (x : J₀) (ctx : List (LabRef (1 + 2 * N)))
    (Lx : List (CompiledLetter N × LabRef (1 + 2 * N))) (vs : List (LabVal D (1 + 2 * N))) (e' : J₀ ≃ J₀)
    {r₀ : List (Fin Tb.letters)}
    (E : PExpr (QCode (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N)) (qInpQ ρ) (qOutQ ρ) []
      (Lx.map (fun x => ρ.letter x.1) ++ r₀))
    (RL' : QRotLocal ρ (qBlkU ρ Bf σ (qPureCupRW ρ hsd hμ spS crd spQ w) a b) (tagSteps tagTr)
      (codeTrOf lineR) ctx Lx vs e'
      (fun y => qMatU ρ roleOf tagTr lineR Bf hsupp σ (qPureCupRW ρ hsd hμ spS crd spQ w) a b y))
    (RL : QRotLocal ρ (qBlkU ρ Bf σ (qRelCupS ρ hsd μ spS crd (K := P.K) εS) a b) (tagSteps tagTr) (codeTrOf lineR)
      ctx Lx vs
      e' (fun y => qMatU ρ roleOf tagTr lineR Bf hsupp σ (qRelCupS ρ hsd μ spS crd (K := P.K) εS) a b y))
    (hE : PExpr.value dQ (qMatU ρ roleOf tagTr lineR Bf hsupp σ (qPureCupRW ρ hsd hμ spS crd spQ w) a b x) E =
      PExpr.value dQ (qMatU ρ roleOf tagTr lineR Bf hsupp σ (qRelCupS ρ hsd μ spS crd (K := P.K) εS) a b x) E)
    (hES : ∀ y, PExpr.value dQ (qMatU ρ roleOf tagTr lineR Bf hsupp σ (qRelCupS ρ hsd μ spS crd (K := P.K) εS) a b x)
      E y ()
      ≠ 0 → SelI (fun x => ρ.letter x.1) (fun i xi o => grSuppOn (qCrd crd) s spQ (ρ.letter xi.1)
        (wiresLabel (tagSteps tagTr) (codeTrOf lineR) (e' x) (vs.take i))
        (wiresLabel (tagSteps tagTr) (codeTrOf lineR) (e' x) (vs.take (i + 1))) (qBitEmbK hμ spS _ o)) Lx r₀ y) :
    PExpr.value dQ (qMatU ρ roleOf tagTr lineR Bf hsupp σ (qPureCupRW ρ hsd hμ spS crd spQ w) a b x)
        (qRotE ρ ctx Lx E) =
      PExpr.value dQ (qMatU ρ roleOf tagTr lineR Bf hsupp σ (qRelCupS ρ hsd μ spS crd (K := P.K) εS) a b x)
        (qRotE ρ ctx Lx E) := by
  refine value_rotWordG_congrI (fun x => ρ.letter x.1) (fun x => ρ.letter (CompiledLetter.dualL x.1))
    (qCupCode ρ false ctx) (qCupCode ρ true ctx) (qInpQ_cup ρ ctx) (qOutQ_cup ρ ctx) (qInpQ_cap ρ ctx)
    (qOutQ_cap ρ ctx) _ _ Lx E _ ?_ ?_ ?_ hE hES
  · intro i hi d e₀
    rw [RL'.1 x i hi, RL.1 x i hi]
    dsimp only
    rw [lvalB_qCup_cupPath, lvalB_qCup_cupPath]
    exact qPureCupRW_eq_ite ρ hsd hμ spS crd spQ hspQ w εS hwS hpos hspDual _ _ _ d e₀
  · intro i hi d e₀
    rw [RL'.2 x i hi, RL.2 x i hi]
    dsimp only
    rw [lvalB_qCap_cupPath, lvalB_qCap_cupPath, qPureCupRW_eq_ite ρ hsd hμ spS crd spQ hspQ w εS hwS hpos hspDual]
    split_ifs
    · rfl
    · exact map_zero σ
  · intro i hi d e₀ e₁ h1 h2
    rw [RL.1 x i hi] at h1
    rw [RL.2 x i hi] at h2
    dsimp only at h1 h2
    rw [lvalB_qCup_cupPath] at h1
    rw [lvalB_qCap_cupPath] at h2
    exact qRelCupS_det ρ hsd spS crd εS _ _ _ _ _ d e₀ e₁ h1 (fun h0 => h2 (by rw [h0, map_zero]))

include hinj hpos hspQ hspDual hwS hBflag hσ in
/-- **The labelled four-copy expression has the same value with the signed pure and with the signed relaxed cups** at
the local
matrices of every exterior label (Lemmas 17.26 and 17.27: the dual basis on a reversed wire), on tuples agreeing at
the key of the step, when the atoms of the compiled expression have labelled frames projecting onto the supports of
the letters and the supports are dual on the reversed wire. -/
theorem value_qCmpExpr_relCupS {SA : Set (RefAtom (withReaders Tb.signature))}
    {Wf : ∀ x (_ _ : J₀), Matrix (Fin (strandDim (d := sd * 2) s x)) (Fin (pdim Φ (someL σ') x)) ℂ}
    (hP : LetterProj Wf (grSuppOn (qCrd crd) s spQ))
    (R : AtomRelL Φ Cf σ' P κ e s SA kt (fun t => padBlk (qBitEmbK hμ spS) (Bf t)) Wf) (groups : List (Group N W))
    (hrun : runLayers ρ.words [.even] (groups.flatMap (Group.layers ρ.words)) = some [])
    (hS : ∀ a ∈ compiledAtomsS ρ cfg groups, a ∈ SA) (j : ℕ) (g : Group N W)
    (hg : groups[j]? = some g) (l r : List (CompiledLetter N))
    (eb : Expr Tb.signature ([CompiledLetter.even].map ρ.letter) ((l ++ g.role.input ++ r).map ρ.letter))
    (hb : buildLayers ρ [.even] ((groups.take j).flatMap (Group.layers ρ.words)) = some ⟨l ++ g.role.input ++ r, eb⟩)
    (hlen : l.length = g.posOf) (a b : Fin kt → Fin D) (x : J₀) :
    PExpr.value dQ (qMatU ρ roleOf tagTr lineR Bf hsupp σ (qPureCupRW ρ hsd hμ spS crd spQ w) a b x)
        (qCmpExpr ρ ((qLegXs (l ++ g.role.input ++ r) (prefixStateL ρ cfg groups j).2.2.1).take g.posOf)
        (((qLegXs (l ++ g.role.input ++ r) (prefixStateL ρ cfg groups j).2.2.1).drop g.posOf).take
          g.role.input.length)
        ((l ++ g.role.input ++ r).drop (g.posOf + g.role.input.length))
        (castP rfl (congrArg (List.map ρ.letter) (qLegXs_split (l ++ g.role.input ++ r) _ _ _))
          (decorateL (compiledRefsL ρ cfg groups) (compiledReaderRefsL ρ cfg groups) (prefixExpr ρ eb) 0 0))) =
      PExpr.value dQ (qMatU ρ roleOf tagTr lineR Bf hsupp σ (qRelCupS ρ hsd μ spS crd (K := P.K) εS) a b x)
        (qCmpExpr ρ ((qLegXs (l ++ g.role.input ++ r) (prefixStateL ρ cfg groups j).2.2.1).take g.posOf)
        (((qLegXs (l ++ g.role.input ++ r) (prefixStateL ρ cfg groups j).2.2.1).drop g.posOf).take
          g.role.input.length)
        ((l ++ g.role.input ++ r).drop (g.posOf + g.role.input.length))
        (castP rfl (congrArg (List.map ρ.letter) (qLegXs_split (l ++ g.role.input ++ r) _ _ _))
          (decorateL (compiledRefsL ρ cfg groups) (compiledReaderRefsL ρ cfg groups) (prefixExpr ρ eb) 0 0))) := by
  set tS := tagSteps (J₀ := J₀) tagTr with htS
  set cS := codeTrOf lineR with hcS
  set ls := (prefixStateL ρ cfg groups j).2.2.1 with hls
  set za := List.ofFn a with hza
  set zb := List.ofFn b with hzb
  obtain ⟨w₁, w', hrA, -⟩ := run_prefix_group ρ groups hrun j g hg
  obtain ⟨e₁, hb₁⟩ := buildLayers_of_run ρ [.even] w₁ _ hrA
  have hw₁ : (l ++ g.role.input ++ r) = w₁ := by
    rw [hb] at hb₁
    exact congrArg Sigma.fst (Option.some.inj hb₁)
  have hr : runLayers ρ.words [.even] ((groups.take j).flatMap (Group.layers ρ.words)) =
      some (l ++ g.role.input ++ r) := by
    rw [hw₁]; exact hrA
  have hlsw : ls.length = (l ++ g.role.input ++ r).length :=
    length_layersStateSL_labs ρ cfg _ [.even] [(false, 0)] [codeLab unitTrCode] 0 _ hr rfl
  have hwl : (l ++ g.role.input ++ r).length = g.posOf + g.role.input.length + r.length := by
    simp only [List.length_append, hlen]
  have hsnd := map_snd_qLegXs _ ls hlsw
  set Lx := (qLegXs (l ++ g.role.input ++ r) ls).take g.posOf with hLx
  set Ux := ((qLegXs (l ++ g.role.input ++ r) ls).drop g.posOf).take g.role.input.length with hUx
  have hLs : Lx.map Prod.snd = ls.take g.posOf := by rw [hLx, List.map_take, hsnd]
  have hUs : Ux.map Prod.snd = (ls.drop g.posOf).take g.role.input.length := by
    rw [hUx, List.map_take, List.map_drop, hsnd]
  have hk1 : Lx.length = g.posOf := by
    simp only [hLx, List.length_take, qLegXs, List.length_mapIdx, hwl]; omega
  have hk2 : Ux.length = g.role.input.length := by
    simp only [hUx, List.length_take, List.length_drop, qLegXs, List.length_mapIdx, hwl]; omega
  set vsB := ls.map (refLab (zb, zb)) with hvsB
  have hTB : vsB.take Lx.length = (Lx.map Prod.snd).map (refLab (zb, zb)) := by
    rw [hk1, hLs, hvsB, List.map_take]
  have hUB : (vsB.drop Lx.length).take Ux.length = (Ux.map Prod.snd).map (refLab (zb, zb)) := by
    rw [hk1, hk2, hUs, hvsB, List.map_take, List.map_drop]
  have hTB2 : vsB.take (Lx.length + Ux.length) = ((Lx ++ Ux).map Prod.snd).map (refLab (zb, zb)) := by
    rw [List.take_add, hTB, hUB, List.map_append, List.map_append]
  set ctx₁ := (Lx.map Prod.snd).map (whichLabRef false) ++ bentLabs ((Lx.map Prod.snd).map (whichLabRef true))
    with hctx₁
  set ctx₂ := (Lx.map Prod.snd).map (whichLabRef false) ++ (Ux.map Prod.snd).map (whichLabRef true) ++
    bentLabs ((Lx.map Prod.snd ++ Ux.map Prod.snd).map (whichLabRef true)) with hctx₂
  set e₁' := wiresEquiv (Λ := J₀) tS cS (ctx₁.map (refLab (za, zb))) with he₁'
  set e₂' := wiresEquiv (Λ := J₀) tS cS (ctx₂.map (refLab (za, zb))) with he₂'
  have hwp : ∀ (bb : Bool) (S : List (LabRef (1 + 2 * N))), (S.map (whichLabRef bb)).map (refLab (za, zb)) =
      S.map (refLab (if bb then (zb, zb) else (za, za))) := fun bb S => by
    rw [map_refLab_which]; cases bb <;> rfl
  have hbp : ∀ (S : List (LabRef (1 + 2 * N))), (bentLabs (S.map (whichLabRef true))).map (refLab (za, zb)) =
      (bentLabs S).map (refLab (zb, zb)) := fun S => by
    rw [map_refLab_bent_which]; rfl
  have he₁ : ∀ y, e₁' y = wiresLabel tS cS (wiresLabel tS cS y
      (((Lx.map Prod.snd).map (whichLabRef false)).map (refLab (za, zb))))
      ((bentLabs (Lx.map Prod.snd)).map (refLab (zb, zb))) := fun y => by
    rw [he₁', wiresEquiv_apply, hctx₁, List.map_append, wiresLabel_append, hbp]
  have he₂ : ∀ y, e₂' y = wiresLabel tS cS (wiresLabel tS cS y
      (((Lx.map Prod.snd).map (whichLabRef false) ++ (Ux.map Prod.snd).map (whichLabRef true)).map
        (refLab (za, zb))))
      ((bentLabs ((Lx ++ Ux).map Prod.snd)).map (refLab (zb, zb))) := fun y => by
    rw [he₂', wiresEquiv_apply, hctx₂, List.map_append (f := refLab (za, zb)) (l₁ := _ ++ _), wiresLabel_append,
      List.map_append (f := Prod.snd) (l₁ := Lx) (l₂ := Ux), hbp]
  have HP := qCmpLocal_of (ρ := ρ) (roleOf := roleOf) (tagTr := tagTr) (lineR := lineR) (Bf := Bf) (hsupp := hsupp)
    (σ := σ) (cupQ := qPureCupRW ρ hsd hμ spS crd spQ w) (hBflag := hBflag) hσ a b
  have HR := qCmpLocal_of (ρ := ρ) (roleOf := roleOf) (tagTr := tagTr) (lineR := lineR) (Bf := Bf) (hsupp := hsupp)
    (σ := σ) (cupQ := qRelCupS ρ hsd μ spS crd (K := P.K) εS) (hBflag := hBflag) hσ a b
  have hemb := qBitEmbK_injective hμ spS hpos
  -- the support of the copies reading the second tuple
  have hsel : ∀ (ctx : List (LabRef (1 + 2 * N))) (Ms : List (CompiledLetter N × LabRef (1 + 2 * N)))
      {W₀ r₀ : List (Fin Tb.letters)} (hW₀ : (l ++ g.role.input ++ r).map ρ.letter = W₀)
      (hw : W₀ = (qWhichX true Ms).map (fun xi : CompiledLetter N × LabRef (1 + 2 * N) => ρ.letter xi.1) ++ r₀)
      (y : WordIdx dQ ((qWhichX true Ms).map (fun xi : CompiledLetter N × LabRef (1 + 2 * N) => ρ.letter xi.1) ++ r₀)),
      PExpr.value dQ (qMatU ρ roleOf tagTr lineR Bf hsupp σ (qRelCupS ρ hsd μ spS crd (K := P.K) εS) a b x)
        (castP rfl hw (qCopyE ρ (fun c => qPrependAtom ctx (qWhichAtom true c)) (qPrependWhich_fst ctx true)
        (castP rfl hW₀ (decorateL (compiledRefsL ρ cfg groups) (compiledReaderRefsL ρ cfg groups)
          (prefixExpr ρ eb) 0 0)))) y () ≠ 0 →
      SelI (fun xi : CompiledLetter N × LabRef (1 + 2 * N) => ρ.letter xi.1) (fun i xi o => grSuppOn (qCrd crd) s spQ
        (ρ.letter xi.1) (wiresLabel tS cS (wiresLabel tS cS x (ctx.map (refLab (za, zb)))) (vsB.take i))
        (wiresLabel tS cS (wiresLabel tS cS x (ctx.map (refLab (za, zb)))) (vsB.take (i + 1)))
        (qBitEmbK hμ spS _ o)) (qWhichX true Ms) r₀ y := by
    intro ctx Ms W₀ r₀ hW₀ hw y hy
    rw [value_castP, Matrix.submatrix_apply, value_qCopyT ρ roleOf tagTr lineR Bf hsupp hBflag σ hσ
      (qRelCupS ρ hsd μ spS crd (K := P.K) εS) a b x ctx, value_castP, Matrix.submatrix_apply] at hy
    have hs := suppW_prefix_of_value ρ roleOf hinj tagTr lineR (qBitEmbK hμ spS) hemb Bf hsupp cfg hP R groups hrun
      hS j eb hb b _ _ hy
    simp only [Equiv.cast_apply, cast_cast] at hs
    exact selI_of_suppW (fun xi : CompiledLetter N × LabRef (1 + 2 * N) => ρ.letter xi.1) (qBitEmbK hμ spS)
      (grSuppOn (qCrd crd) s spQ)
      (fun i => wiresLabel tS cS (wiresLabel tS cS x (ctx.map (refLab (za, zb)))) (vsB.take i)) _ _
      (wiresPath tS cS (wiresLabel tS cS x (ctx.map (refLab (za, zb)))) vsB) (fun i hi => rfl) y
      (suppW_cast (qBitEmbK hμ spS) (grSuppOn (qCrd crd) s spQ)
        (fun w => wiresPath tS cS (wiresLabel tS cS x (ctx.map (refLab (za, zb)))) vsB (w := w)) (hW₀.trans hw) _ y
        hs)
  dsimp only [qCmpExpr]
  refine value_comp_congr _ _ (value_comp_congr _ _ (value_comp_congr _ _ ?_ (value_castP_congr _ _ _ _
    (value_tensor_congr _ _ (value_id_congr _ _ _) (value_tensor_congr _ _ (value_castP_congr _ _ _ _ ?_)
      (value_id_congr _ _ _))))) (value_castP_congr _ _ _ _ (value_tensor_congr _ _ (value_id_congr _ _ _)
        (value_tensor_congr _ _ ?_ (value_id_congr _ _ _))))) ?_
  · rw [value_qCopy0 ρ roleOf tagTr lineR Bf hsupp hBflag σ hσ (qPureCupRW ρ hsd hμ spS crd spQ w),
      value_qCopy0 ρ roleOf tagTr lineR Bf hsupp hBflag σ hσ (qRelCupS ρ hsd μ spS crd (K := P.K) εS)]
  · exact value_qRotE_relCupS ρ roleOf tagTr lineR hsd hpos hμ spS crd spQ hspQ hspDual w εS hwS Bf hsupp σ a b x _ _
      vsB e₁' _
      (qRotLocal_of ρ tagTr lineR _ za zb _ Lx vsB e₁' _ hTB he₁ (HP.cup · _) (HP.cap · _))
      (qRotLocal_of ρ tagTr lineR _ za zb _ Lx vsB e₁' _ hTB he₁ (HR.cup · _) (HR.cap · _))
      (value_castP_congr _ _ _ _ (by rw [value_qCopyT ρ roleOf tagTr lineR Bf hsupp hBflag σ hσ
        (qPureCupRW ρ hsd hμ spS crd spQ w), value_qCopyT ρ roleOf tagTr lineR Bf hsupp hBflag σ hσ
        (qRelCupS ρ hsd μ spS crd (K := P.K) εS)]))
      (hsel ctx₁ Lx _ _)
  · refine (value_flipG σ qSwap (qInpQ_swap ρ) (qOutQ_swap ρ) _
        (value_swap_of_heq σ _ qSwap (qInpQ_swap ρ) (qOutQ_swap ρ) (HP.swapM x)) _).trans
      ((congrArg (fun X => Xᵀ.map σ) ?_).trans (value_flipG σ qSwap (qInpQ_swap ρ) (qOutQ_swap ρ) _
        (value_swap_of_heq σ _ qSwap (qInpQ_swap ρ) (qOutQ_swap ρ) (HR.swapM x)) _).symm)
    exact value_castP_congr _ _ _ _ (value_qRotE_relCupS ρ roleOf tagTr lineR hsd hpos hμ spS crd spQ hspQ hspDual w εS
        hwS Bf
        hsupp σ a b x _ _ vsB e₂' _
        (qRotLocal_of ρ tagTr lineR _ za zb _ (Lx ++ Ux) vsB e₂' _ (by rw [List.length_append]; exact hTB2) he₂
          (HP.cup · _) (HP.cap · _))
        (qRotLocal_of ρ tagTr lineR _ za zb _ (Lx ++ Ux) vsB e₂' _ (by rw [List.length_append]; exact hTB2) he₂
          (HR.cup · _) (HR.cap · _))
        (value_castP_congr _ _ _ _ (by rw [value_qCopyT ρ roleOf tagTr lineR Bf hsupp hBflag σ hσ
          (qPureCupRW ρ hsd hμ spS crd spQ w), value_qCopyT ρ roleOf tagTr lineR Bf hsupp hBflag σ hσ
          (qRelCupS ρ hsd μ spS crd (K := P.K) εS)]))
        (hsel ctx₂ (Lx ++ Ux) _ _))
  · rw [value_flipG σ qSwap (qInpQ_swap ρ) (qOutQ_swap ρ) _
        (value_swap_of_heq σ _ qSwap (qInpQ_swap ρ) (qOutQ_swap ρ) (HP.swapM x)),
      value_flipG σ qSwap (qInpQ_swap ρ) (qOutQ_swap ρ) _
        (value_swap_of_heq σ _ qSwap (qInpQ_swap ρ) (qOutQ_swap ρ) (HR.swapM x)),
      value_qCopy0 ρ roleOf tagTr lineR Bf hsupp hBflag σ hσ (qPureCupRW ρ hsd hμ spS crd spQ w),
      value_qCopy0 ρ roleOf tagTr lineR Bf hsupp hBflag σ hσ (qRelCupS ρ hsd μ spS crd (K := P.K) εS)]

include hinj hpos hspQ hspDual hwS hsupp hBflag hσ in
/-- **The labelled four-copy expression has the same labelled evaluation with the padded blocks of the codes with the
signed pure and with the signed relaxed cups** at every exterior label, on tuples agreeing at the key of the step
Lemma 17.27. -/
theorem lvalB_qCmpExpr_relCupS {SA : Set (RefAtom (withReaders Tb.signature))}
    {Wf : ∀ x (_ _ : J₀), Matrix (Fin (strandDim (d := sd * 2) s x)) (Fin (pdim Φ (someL σ') x)) ℂ}
    (hP : LetterProj Wf (grSuppOn (qCrd crd) s spQ))
    (R : AtomRelL Φ Cf σ' P κ e s SA kt (fun t => padBlk (qBitEmbK hμ spS) (Bf t)) Wf) (groups : List (Group N W))
    (hrun : runLayers ρ.words [.even] (groups.flatMap (Group.layers ρ.words)) = some [])
    (hS : ∀ a ∈ compiledAtomsS ρ cfg groups, a ∈ SA) (j : ℕ) (g : Group N W)
    (hg : groups[j]? = some g) (l r : List (CompiledLetter N))
    (eb : Expr Tb.signature ([CompiledLetter.even].map ρ.letter) ((l ++ g.role.input ++ r).map ρ.letter))
    (hb : buildLayers ρ [.even] ((groups.take j).flatMap (Group.layers ρ.words)) = some ⟨l ++ g.role.input ++ r, eb⟩)
    (hlen : l.length = g.posOf) (a b : Fin kt → Fin D)
    (hk : keyOf (groupKeyPos ρ cfg g (prefixStateL ρ cfg groups j)) a =
      keyOf (groupKeyPos ρ cfg g (prefixStateL ρ cfg groups j)) b) (x : J₀) :
    lvalB (padBlk (qBitEmbK hμ spS) (qBlkU ρ Bf σ (qRelCupS ρ hsd μ spS crd (K := P.K) εS) a b))
        (qCmpExpr ρ ((qLegXs (l ++ g.role.input ++ r) (prefixStateL ρ cfg groups j).2.2.1).take g.posOf)
        (((qLegXs (l ++ g.role.input ++ r) (prefixStateL ρ cfg groups j).2.2.1).drop g.posOf).take
          g.role.input.length)
        ((l ++ g.role.input ++ r).drop (g.posOf + g.role.input.length))
        (castP rfl (congrArg (List.map ρ.letter) (qLegXs_split (l ++ g.role.input ++ r) _ _ _))
          (decorateL (compiledRefsL ρ cfg groups) (compiledReaderRefsL ρ cfg groups) (prefixExpr ρ eb) 0 0)))
        (atLabel x, ()) (atLabel x, ()) =
      lvalB (padBlk (qBitEmbK hμ spS) (qBlkU ρ Bf σ (qPureCupRW ρ hsd hμ spS crd spQ w) a b))
        (qCmpExpr ρ ((qLegXs (l ++ g.role.input ++ r) (prefixStateL ρ cfg groups j).2.2.1).take g.posOf)
        (((qLegXs (l ++ g.role.input ++ r) (prefixStateL ρ cfg groups j).2.2.1).drop g.posOf).take
          g.role.input.length)
        ((l ++ g.role.input ++ r).drop (g.posOf + g.role.input.length))
        (castP rfl (congrArg (List.map ρ.letter) (qLegXs_split (l ++ g.role.input ++ r) _ _ _))
          (decorateL (compiledRefsL ρ cfg groups) (compiledReaderRefsL ρ cfg groups) (prefixExpr ρ eb) 0 0)))
        (atLabel x, ()) (atLabel x, ()) := by
  have hemb := qBitEmbK_injective hμ spS hpos
  have HP := qCmpLocal_of (ρ := ρ) (roleOf := roleOf) (tagTr := tagTr) (lineR := lineR) (Bf := Bf) (hsupp := hsupp)
    (σ := σ) (cupQ := qPureCupRW ρ hsd hμ spS crd spQ w) (hBflag := hBflag) hσ a b
  have HR := qCmpLocal_of (ρ := ρ) (roleOf := roleOf) (tagTr := tagTr) (lineR := lineR) (Bf := Bf) (hsupp := hsupp)
    (σ := σ) (cupQ := qRelCupS ρ hsd μ spS crd (K := P.K) εS) (hBflag := hBflag) hσ a b
  rw [lvalB_padBlk_closed _ hemb, lvalB_padBlk_closed _ hemb,
    lvalB_qCmpExpr_local ρ roleOf hinj tagTr lineR Bf hsupp cfg _ σ a b _ HR.swapB HR.swapM HR.copyB0 HR.copyBT
      HR.copyM0 HR.copyMT HR.cup HR.cap groups hrun j g hg l r eb hb hlen hk x,
    lvalB_qCmpExpr_local ρ roleOf hinj tagTr lineR Bf hsupp cfg _ σ a b _ HP.swapB HP.swapM HP.copyB0 HP.copyBT
      HP.copyM0 HP.copyMT HP.cup HP.cap groups hrun j g hg l r eb hb hlen hk x,
    value_qCmpExpr_relCupS ρ roleOf hinj tagTr lineR hsd hpos hμ spS crd spQ hspQ hspDual w εS hwS Bf hsupp hBflag σ hσ
      cfg hP R
      groups hrun hS j g hg l r eb hb hlen a b x]

end ComparisonW

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
