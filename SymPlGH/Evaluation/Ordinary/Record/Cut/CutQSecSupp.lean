module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQTablesC
public import SymPlGH.Evaluation.Ordinary.Record.Q.QSecSuppFrames
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The support of the rotations of the comparisons at the cut on the sectors read off the cups

See Lemmas 17.27 and 17.26.

At the bit split of type Q at the sector vectors read off the configurations, a nonzero matrix part has, at the
positions of `A` of its output, the sectors of the sector vector of its atom (`hεC`, `hsecA`). When the frames read
the sector of `A` of the matrix parts off the strand coordinates (`hWS`), the sector vectors put on every output `A` the
sector `rd` read off its resolved label reference at its left label (`hσR`, `hσRd`), and the cups read the sector of
their letter leg as `rd` at the label one step back (`cutQεCup`), the states of the rotations of every comparison are
supported on the sectors read off the cups (`cutQ_hES`, the hypothesis `hES` of `cutQTablesOfC`).
-/

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary SymPlGH.Geometry LabelProp Strand CodeLegs
open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Record
open SymPlGH SymPlGH.Core SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen
open SymPlGH.Evaluation.Ordinary.Palette (PLetter RoleParity)
open Matrix
open scoped Matrix Kronecker BigOperators

namespace Ribbon

section CutQSecSupp


without_info_trees
open scoped Notation.PΦ

without_info_trees
open scoped SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PL_q

without_info_trees
open scoped Notation.PRo

without_info_trees
open scoped Notation.PEx

without_info_trees
open scoped SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PFam

without_info_trees
open scoped Notation.PSig_2

without_info_trees
open scoped SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PFL

without_info_trees
open scoped Notation.SqG

without_info_trees
open scoped Notation.QBfG

without_info_trees
open scoped Notation.PGr

without_info_trees
open scoped Notation.DEC

without_info_trees
open scoped Notation.SQ

without_info_trees
variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

without_info_trees
variable (F : Alphabet (PLetter Lf.period))
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {line neutral evenSort : PLetter Lf.period → Prop}
  {reader : ∀ W : Word (PLetter Lf.period), Set (Mat F.dim W W)}
  {Rg : RegularFibre F J₀} (Pp : PlainPalette Rg line neutral evenSort reader) (gg : FibreGauge Rg)
  {Dp : ℕ} (C₀ : CodeFibre Pp.fibre Dp) (O : CodeOps F) (hO : OpsLiteral C₀ O)
  (RQℓ : ∀ x : Fin (physTables T R).letters, Mat F.dim (.letter (someL (physLetterT T R) x))
    (.tensor codeLetter (.letter (someL (physLetterT T R) x))))
  (hRQℓ : ∀ x, RReal (F := F) (RQℓ x))
  (RQ : ∀ x : Fin (physTables T R).letters, Mat F.dim (.letter (someL (physLetterT T R) x))
    (.tensor codeLetter (.letter (someL (physLetterT T R) x))))
  (h_rq : ∀ x, RReal (F := F) (RQ x))
  (gR : ∀ c : Fin (physTables T R).signature.coupons, RoleParity (physRoleOf T R c) →
    Mat F.dim (ofList (someL (physLetterT T R)) ((physTables T R).signature.input c))
      (ofList (someL (physLetterT T R)) ((physTables T R).signature.output c)))
  (hgR : ∀ c h, RReal (F := F) (gR c h))
  (hzero : ∀ X Y : Word (PLetter Lf.period), RReal (F := F) (0 : Mat F.dim X Y))
  {D : ℕ} [NeZero D] (e : Fin D ≃ Fin Dp)
  (LB : LetterBends PRo F (physLetterT T R))
  {Gl : Type} [CommGroup Gl] [DecidableEq Gl] (tagTr : Fin D → Gl) [MulAction Gl J₀]
  (lineR : LineLetter Lf.period → Equiv.Perm J₀)

attribute [local instance] CutQCoords.dec CutQCoords.grp CutQCoords.deq CutQCoords.nz

without_info_trees
variable {LB} (C : CutQCoords T R F Pp gg LB (D := D))
  (sec : ∀ x, Fin (C.Cq.dim₀ x) → Fin 2) (rS : Fin (physTables T R).letters → Bool)
  (hμ : ∀ x, C.Cq.μx x = 1 ∨ C.Cq.μx x = 2) (hA : C.Cq.μx ((PRo).letter .even) = 2)
  (hXo : ∀ o, C.Cq.μx ((PRo).letter (.odd o)) = 2) (hL : ∀ r b, C.Cq.μx ((PRo).letter (.line r b)) = 1)
  (hsec0 : ∀ x t, ¬ QIsX PRo x → sec x t = 0)
  (offK : NonemptyConnectedPublicGraphInput → Fin (PSig).coupons → J₀ → J₀ → Fin 2)
  (uEt : ∀ G : NonemptyConnectedPublicGraphInput, (Fin (tagCount (PEx G)) → Fin D) → RefAtom PSig → J₀ → J₀ →
    Fin 2 × Fin 2)
  (hpar : ∀ (G : NonemptyConnectedPublicGraphInput) (t : Fin (tagCount (PEx G)) → Fin D) (a : RefAtom PSig)
    (b c : J₀)
    (j : WordIdx C.Cq.dim₀ ((PSig).output a.1)) (i : WordIdx C.Cq.dim₀ ((PSig).input a.1))
    (y : WordIdx C.Cq.μx ((PSig).output a.1) × WordIdx C.Cq.μx ((PSig).input a.1)),
    bitBlk C.Cq.sp ((PFL G t) a b c) j i y.1 y.2 ≠ 0 →
      bitSum ((PSig).output a.1) ((PSig).input a.1) y = offK G a.1 b c)
  (hlive : ∀ (G : NonemptyConnectedPublicGraphInput) (t : Fin (tagCount (PEx G)) → Fin D) (a : RefAtom PSig)
    (b c : J₀) (j : WordIdx (pdim PΦ PL) ((PSig).output a.1)) (i : WordIdx (pdim PΦ PL) ((PSig).input a.1)),
    (¬ AllLive (fullCoords PΦ PL) C.live ((PSig).output a.1) j ∨
      ¬ AllLive (fullCoords PΦ PL) C.live ((PSig).input a.1) i) → (PFam G t) a b c j i = 0)
  (hfib : ∀ (G : NonemptyConnectedPublicGraphInput) (t : Fin (tagCount (PEx G)) → Fin D) (a : RefAtom PSig)
    (p : Path J₀ ((PSig).input a.1)) (q : Path J₀ ((PSig).output a.1)),
    q 0 = p 0 → q (Fin.last _) = p (Fin.last _) →
    fibreLawP lineR (tagSteps tagTr) PRo (physRoleOf T R) (List.ofFn t, List.ofFn t) a p ≠ some q →
    fibreBlkK (fullCoords PΦ PL) (PFam G t) a p q = 0)
  (hΨc : ∀ (G : NonemptyConnectedPublicGraphInput) (t : Fin (tagCount (PEx G)) → Fin D) c (r r' : TagRefs),
    refConfig (List.ofFn t, List.ofFn t) r = refConfig (List.ofFn t, List.ofFn t) r' →
      (PFam G t) (c, r) = (PFam G t) (c, r'))
  (huc : ∀ (G : NonemptyConnectedPublicGraphInput) (t : Fin (tagCount (PEx G)) → Fin D) c (r r' : TagRefs),
    refConfig (List.ofFn t, List.ofFn t) r = refConfig (List.ofFn t, List.ofFn t) r' →
      ∀ b d, uEt G t (c, r) b d = uEt G t (c, r') b d)
  (hΨp : ∀ (G : NonemptyConnectedPublicGraphInput) (z z' : Fin (tagCount (PEx G)) → Fin D)
    (a : RefAtomL PSig (1 + 2 * Lf.period)),
    (∀ p ∈ refPos a, (List.ofFn z).getD p 0 = (List.ofFn z').getD p 0) →
      (PFam G z) (forgetL a) = (PFam G z') (forgetL a))
  (hup : ∀ (G : NonemptyConnectedPublicGraphInput) (z z' : Fin (tagCount (PEx G)) → Fin D)
    (a : RefAtomL PSig (1 + 2 * Lf.period)),
    (∀ p ∈ refPos a, (List.ofFn z).getD p 0 = (List.ofFn z').getD p 0) →
      ∀ b d, uEt G z (forgetL a) b d = uEt G z' (forgetL a) b d)
  (hIK : Complex.I ∈ RingHom.fieldRange R.L.complexEmbedding)
  (hK : ∀ (G : NonemptyConnectedPublicGraphInput) (t : Fin (tagCount (PEx G)) → Fin D) (a : RefAtom PSig)
    (b c : J₀)
    (j : WordIdx (pdim PΦ PL) ((PSig).output a.1)) (i : WordIdx (pdim PΦ PL) ((PSig).input a.1)),
    (PFam G t) a b c j i ∈ R.L.complexEmbedding.range)



open Classical

without_info_trees
variable (Q : CutQEpsSplit (T := T) (R := R) (F := F) (Pp := Pp) (gg := gg) (C₀ := C₀) (O := O) (hO := hO)
  (RQℓ := RQℓ) (hRQℓ := hRQℓ) (RQ := RQ) (h_rq := h_rq) (gR := gR) (hgR := hgR) (hzero := hzero) (e := e) (C := C)
  (sec := sec) (rS := rS) (uEt := uEt))
  (offK₀ : Fin (PSig).coupons → J₀ → J₀ → Fin 2)
  (hoffK : ∀ G, offK G = offK₀)
  (uC : Fin (PSig).coupons → Config D → J₀ → J₀ → Fin 2 × Fin 2)
  (huC : ∀ G t (a : RefAtom PSig) b d, uEt G t a b d = uC a.1 (refConfig (List.ofFn t, List.ofFn t) a.2) b d)
  (εCup : ∀ a' : Fin (physTables T R).letters, Config D → J₀ → LabVal D (1 + 2 * Lf.period) →
    LabVal D (1 + 2 * Lf.period) → SecW PRo [qDualLetter PRo a', a'] [])
  (hσc : ∀ z, R.L.complexEmbedding (R.σ z) = star (R.L.complexEmbedding z))
  (rd : Fin (physTables T R).letters → LabVal D (1 + 2 * Lf.period) → J₀ → Fin 2)

/-- **The cups reading the sector of their letter leg off its resolved label reference**: the sector `rd` of the
letter at the reference of the leg, at the label one step back over the reflected reference. -/
def cutQεCup : ∀ a' : Fin (physTables T R).letters, Config D → J₀ → LabVal D (1 + 2 * Lf.period) →
    LabVal D (1 + 2 * Lf.period) → SecW PRo [qDualLetter PRo a', a'] [] :=
  fun a' _ l v₀ v₁ _ => rd a' v₁ (labStep (tagSteps tagTr) (codeTrOf lineR) v₀ • l)

/-- **The cells of the cups of `cutQεCup` read the sector of the letter leg as `rd`** at the label one step back (the
hypothesis `hgC`), when `rd` vanishes off `A`. -/
theorem cupSecC_cutQεCup (hrd0 : ∀ x v l, x ≠ (PRo).letter .even → rd x v l = 0)
    (a' : Fin (physTables T R).letters) (τc : Config D) (l : J₀) (v : LabVal D (1 + 2 * Lf.period)) :
    cupSecC PRo (cutQεCup T R tagTr lineR rd) a' τc l (revVal v) v =
      rd a' v (labStep (tagSteps tagTr) (codeTrOf lineR) (revVal v) • l) := by
  unfold cupSecC secOut
  split_ifs with h
  · rfl
  · have ha : a' ≠ (PRo).letter .even := fun ha => h ⟨by simp, by simp [ha]⟩
    rw [hrd0 _ _ _ ha]

set_option maxHeartbeats 300000 in
include hσc in
/-- **The states of the rotations of every comparison at the cut are supported on the sectors read off the cups**
(the hypothesis `hES` of `cutQTablesOfC`): when the frames read the sector of `A` of the matrix parts off the strand
coordinates (`hWS`), `εS` and `rd` vanish off `A`, the sector vectors put on every output `A` of a role (`hσR`) and of
a reader (`hσRd`) at the label path of the law the sector `rd` read off its resolved label reference at its left label,
and the cups read the sector of their letter leg as `rd` at the label one step back (`hgC`). -/
theorem cutQ_hES
    (hWS : ∀ x l l' u t, C.Q.W₀ C.crd x l l' u t ≠ 0 → x = (PRo).letter .even → C.εS x l l' u = Q.secA x t)
    (hεS0 : ∀ x l l' u, x ≠ (PRo).letter .even → C.εS x l l' u = 0)
    (hrd0 : ∀ x v l, x ≠ (PRo).letter .even → rd x v l = 0)
    (hσR : ∀ (G : NonemptyConnectedPublicGraphInput) (t : Fin (tagCount (PEx G)) → Fin D)
      (k : CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀)) (refs : TagRefs) p q,
      fibreLawP lineR (tagSteps tagTr) PRo (physRoleOf T R) (List.ofFn t, List.ofFn t)
        (Fin.castAdd (physTables T R).letters ((PRo).coupon k), refs) p = some q →
      ∀ m (hm : m < ((PSig).output (Fin.castAdd (physTables T R).letters ((PRo).coupon k))).length),
        ((PSig).output (Fin.castAdd (physTables T R).letters ((PRo).coupon k)))[m] = (PRo).letter .even →
        tOε PRo (Fin.castAdd (physTables T R).letters ((PRo).coupon k), refs)
          (Q.εC (Fin.castAdd (physTables T R).letters ((PRo).coupon k)) (refConfig (List.ofFn t, List.ofFn t) refs)
            (p 0) (p (Fin.last _))) m =
          rd ((PRo).letter .even) (((outLabs (PRo).words k refs).map (refLab (List.ofFn t, List.ofFn t))).getD m
            labDflt)
            (wiresLabel (tagSteps tagTr) (codeTrOf lineR) (p 0)
              (((outLabs (PRo).words k refs).map (refLab (List.ofFn t, List.ofFn t))).take m)))
    (hσRd : ∀ (G : NonemptyConnectedPublicGraphInput) (t : Fin (tagCount (PEx G)) → Fin D)
      (b : CompiledLetter Lf.period) (r : ℕ) p q, IsSortT PRo ((PRo).letter b) →
      fibreLawP lineR (tagSteps tagTr) PRo (physRoleOf T R) (List.ofFn t, List.ofFn t)
        (Fin.natAdd (physTables T R).signature.coupons ((PRo).letter b), readerRefs r) p = some q →
      ∀ m (hm : m < ((PSig).output (Fin.natAdd (physTables T R).signature.coupons ((PRo).letter b))).length),
        ((PSig).output (Fin.natAdd (physTables T R).signature.coupons ((PRo).letter b)))[m] = (PRo).letter .even →
        tOε PRo (Fin.natAdd (physTables T R).signature.coupons ((PRo).letter b), readerRefs r)
          (Q.εC (Fin.natAdd (physTables T R).signature.coupons ((PRo).letter b))
            (refConfig (List.ofFn t, List.ofFn t) (readerRefs r)) (p 0) (p (Fin.last _))) m =
          rd ((PRo).letter .even)
            ([refLab (List.ofFn t, List.ofFn t) (tagLab (false, r) : LabRef (1 + 2 * Lf.period))].getD m labDflt)
            (wiresLabel (tagSteps tagTr) (codeTrOf lineR) (p 0)
              ([refLab (List.ofFn t, List.ofFn t) (tagLab (false, r) : LabRef (1 + 2 * Lf.period))].take m)))
    (hgC : ∀ a' τc l v, cupSecC PRo εCup a' τc l (revVal v) v =
      rd a' v (labStep (tagSteps tagTr) (codeTrOf lineR) (revVal v) • l)) :
    ∀ (G : NonemptyConnectedPublicGraphInput) j
      (g : Group Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀)),
      (PGr G)[j]? = some g →
      ∀ (l r : List (CompiledLetter Lf.period))
      (eb : Expr (physTables T R).signature ([CompiledLetter.even].map (PRo).letter)
        ((l ++ g.role.input ++ r).map (PRo).letter)),
      buildLayers PRo [.even] (((PGr G).take j).flatMap (Group.layers (PRo).words)) =
        some ⟨l ++ g.role.input ++ r, eb⟩ →
      l.length = g.posOf → ∀ (a b : Fin (tagCount (PEx G)) → Fin D) (x : J₀),
      QCmpSecSupp PRo (physRoleOf T R) tagTr lineR (sOf_dualL PRo) C.Cq.μx C.spS C.crd C.εS (QBfG G)
        ((SQ).hsupp G) R.σ (cupSecC PRo εCup) a b x
        ((qLegXs (l ++ g.role.input ++ r) (prefixStateL PRo (stdConfig (PRo).words) (PGr G) j).2.2.1).take g.posOf)
        (((qLegXs (l ++ g.role.input ++ r)
          (prefixStateL PRo (stdConfig (PRo).words) (PGr G) j).2.2.1).drop g.posOf).take g.role.input.length)
        ((l ++ g.role.input ++ r).drop (g.posOf + g.role.input.length))
        (castP rfl (congrArg (List.map (PRo).letter) (qLegXs_split (l ++ g.role.input ++ r) _ _ _))
          (decorateL (compiledRefsL PRo (stdConfig (PRo).words) (PGr G))
            (compiledReaderRefsL PRo (stdConfig (PRo).words) (PGr G)) (prefixExpr PRo eb) 0 0)) := by
  intro G j g _ l r eb hb _ a b x
  have hM := fun t a' b' c τ j' i' h m => posSec_of_qSplitAtomsC PRo rS C.Cq hμ hA hXo hL (physRoleOf T R)
    (physRoles_coupon_roleOf T R) sec hsec0 (offK G) Q.εC (fun _ => Q.εOf) (fun t => PFL G t) (uEt G) Q.secA
    (fun _ => Q.hsecA) (Q.hXT G) (hpar G) (Q.hεC G) t a' b' c τ j' i' h m
  have hR := roleSel_qBfQ PRo (physRoleOf T R) (physRoles_roleOf_coupon T R) R.L.complexEmbedding C.spS
    (C.Q.W₀ C.crd) tagTr lineR (fun t => SqG G t) C.εS Q.secA rd hWS hεS0 hrd0
    (fun t a' b' c m => tOε PRo a' (Q.εC a'.1 (refConfig (List.ofFn t, List.ofFn t) a'.2) b' c) m) hM (hσR G)
  have hRd := readSel_qBfQ PRo (physRoleOf T R) R.L.complexEmbedding C.spS
    (C.Q.W₀ C.crd) tagTr lineR (fun t => SqG G t) C.εS Q.secA rd hWS hεS0 hrd0
    (fun t a' b' c m => tOε PRo a' (Q.εC a'.1 (refConfig (List.ofFn t, List.ofFn t) a'.2) b' c) m) hM (hσRd G)
  have hrun := runLayers_of_buildLayers PRo [.even] _ hb
  have hlsw := length_layersStateSL_labs PRo (stdConfig (PRo).words) _ [.even] [(false, 0)] [codeLab unitTrCode] 0
    _ hrun rfl
  have hls : (prefixStateL PRo (stdConfig (PRo).words) (PGr G) j).2.2.1 =
      (((qLegXs (l ++ g.role.input ++ r) (prefixStateL PRo (stdConfig (PRo).words) (PGr G) j).2.2.1).take g.posOf ++
        ((qLegXs (l ++ g.role.input ++ r)
          (prefixStateL PRo (stdConfig (PRo).words) (PGr G) j).2.2.1).drop g.posOf).take g.role.input.length).map
        Prod.snd) ++ (prefixStateL PRo (stdConfig (PRo).words) (PGr G) j).2.2.1.drop
          (g.posOf + g.role.input.length) := by
    rw [← List.take_add, List.map_take, map_snd_qLegXs _ _ hlsw, List.take_append_drop]
  exact qCmpSecSupp_of_walk PRo (physRoleOf T R) (physRoles_roleOf_coupon T R) tagTr lineR (sOf_dualL PRo)
    C.Cq.μx C.spS C.crd C.εS (QBfG G) ((SQ).hsupp G) ((SQ).hBflag G) R.σ
    (fun z => R.L.complexEmbedding.injective (by rw [hσc, hσc, star_star])) (cupSecC PRo εCup) rd
    (stdConfig (PRo).words) hR hRd hgC (PGr G) j eb hb _ _ _ (qLegXs_split _ _ _ _) _ hls a b x

end CutQSecSupp

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
