module

public import SymPlGH.Paper.Section14PlusKeyInnerCoords
public import SymPlGH.Paper.Section14PlusColourKeyDisc
public import SymPlGH.Paper.Section14PlusKeyTopZ

/-!
# The values and top labels of the keys of the discs of a key of Rule 1 (proof of Lemma 14.36)

Let a key of Rule 1 have the data of its disc at its position, its body `b` with expansion `eb₀` standing at the right
of the composite (`[Step.compR]`), and let the arrangement of `b` be read on the expansion with the readers at the
colour turns replaced and read with mirrors. The key of the disc `j` of the body, at the position of the disc in the
juxtaposition, at the lift of the arrangement and at any station, with the colour summands summed (`plusKeyDiscSum`),
has as its value the station row of the disc `j` of the filling at the numbers of its front in the local labels, and as
its top label the list of the disc `j` in the local labels (`plusKeyDiscSum_c1_inner`), when the front numbers of the
keys are read at coordinates fixed by the construction (`frontVarsOf`).

* `DiscAt.of_subAt`: a labelled subexpression at a position stands there;
* `plusKeyDiscSum_val_of`, `plusKeyDiscSum_top_of`: the value and the top label of the disc of a key with the colour
  summands summed, at the labels a tuple names;
* `plusKeyDiscSum_c1_inner`: **the value and the top label of the key of the disc `j` of the body of a key of Rule 1**;
* `c1FrontRows_cast`, `c1FrontTops_cast`: the rows and lists of an arrangement read at an equal arrangement.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Section14Composite
open Matrix SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Paper.StepsDirections SymPlGH.Paper.MovingNames
open SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit

/-! ## A labelled subexpression at a position stands there -/

section Generic

variable {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] (σ : Fin n → H) {G : Type} {readers : Fin n → ℕ}
  {Z : Type}

/-- **A labelled subexpression at a position stands there**, with the exterior word and the coordinate of the
position. -/
theorem DiscAt.of_subAt : ∀ (p : List Step) {u v : List (Fin n)} (e : Expr S u v) (lab : Z → Expr.Labels G readers e)
    (r : H) {u' v' : List (Fin n)} (e' : Expr S u' v') (lab' : Z → Expr.Labels G readers e'),
    subAt e lab p = some ⟨u', v', e', lab'⟩ →
      DiscAt σ e' lab' r e lab p (pathWO e p).1 (pathWO e p).2 (leftLift σ (pathWO e p).1 r)
  | [], _, _, e, lab, r, _, _, e', lab', h => by
      rw [subAt_nil] at h
      cases h
      have hw : pathWO e [] = ([], 0) := by cases e <;> rfl
      rw [hw, leftLift_nil]
      exact DiscAt.here r
  | Step.compL :: p, _, _, .comp f g, lab, r, _, _, e', lab', h =>
      DiscAt.compL (DiscAt.of_subAt p f (fun z => (lab z).2.1) r e' lab' h)
  | Step.compR :: p, _, _, .comp f g, lab, r, _, _, e', lab', h =>
      DiscAt.compR (DiscAt.of_subAt p g (fun z => (lab z).2.2) r e' lab' h)
  | Step.tens_l :: p, _, _, .tensor (v' := v₂) f g, lab, r, _, _, e', lab', h => by
      have hd := DiscAt.tensL (g := g) (lab := lab) (DiscAt.of_subAt p f (fun z => (lab z).2.1) (leftLift σ v₂ r) e'
          lab' h)
      change DiscAt σ e' lab' r (Expr.tensor f g) lab (Step.tens_l :: p) ((pathWO f p).1 ++ v₂) ((pathWO f p).2 + 1)
        (leftLift σ ((pathWO f p).1 ++ v₂) r)
      rw [leftLift_append]
      exact hd
  | Step.tens_r :: p, _, _, .tensor f g, lab, r, _, _, e', lab', h =>
      DiscAt.tensR (DiscAt.of_subAt p g (fun z => (lab z).2.2) r e' lab' h)
  | Step.compL :: _, _, _, .coupon _, _, _, _, _, _, _, h => by simp [subAt] at h
  | Step.compL :: _, _, _, .id _, _, _, _, _, _, _, h => by simp [subAt] at h
  | Step.compL :: _, _, _, .read _, _, _, _, _, _, _, h => by simp [subAt] at h
  | Step.compL :: _, _, _, .tensor _ _, _, _, _, _, _, _, h => by simp [subAt] at h
  | Step.compR :: _, _, _, .coupon _, _, _, _, _, _, _, h => by simp [subAt] at h
  | Step.compR :: _, _, _, .id _, _, _, _, _, _, _, h => by simp [subAt] at h
  | Step.compR :: _, _, _, .read _, _, _, _, _, _, _, h => by simp [subAt] at h
  | Step.compR :: _, _, _, .tensor _ _, _, _, _, _, _, _, h => by simp [subAt] at h
  | Step.tens_l :: _, _, _, .coupon _, _, _, _, _, _, _, h => by simp [subAt] at h
  | Step.tens_l :: _, _, _, .id _, _, _, _, _, _, _, h => by simp [subAt] at h
  | Step.tens_l :: _, _, _, .read _, _, _, _, _, _, _, h => by simp [subAt] at h
  | Step.tens_l :: _, _, _, .comp _ _, _, _, _, _, _, _, h => by simp [subAt] at h
  | Step.tens_r :: _, _, _, .coupon _, _, _, _, _, _, _, h => by simp [subAt] at h
  | Step.tens_r :: _, _, _, .id _, _, _, _, _, _, _, h => by simp [subAt] at h
  | Step.tens_r :: _, _, _, .read _, _, _, _, _, _, _, h => by simp [subAt] at h
  | Step.tens_r :: _, _, _, .comp _ _, _, _, _, _, _, _, h => by simp [subAt] at h

/-- **The rows of an arrangement read at an equal arrangement.** -/
theorem c1FrontRows_cast {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
    {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize) {H' : Type} [Group H']
    (T : LiftedLetters R n H') (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
    (A : H' → Matrix R.Reg R.Reg L.K) {readers' : Fin n → ℕ} (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers' a)
    (ρ : H') {D E : Σ u v : List (Fin n), C1Front S u v} (h : E = D) (lab : E.2.2.Local readers' R.Perms)
    (x : E.2.2.Filling readers' R.Perms) (j : Fin D.2.2.holes) :
    c1FrontRows ML T mat A hreaders ρ D.2.2
        (cast (congrArg (fun p : Σ u v : List (Fin n), C1Front S u v => p.2.2.Local readers' R.Perms) h) lab)
        (cast (congrArg (fun p : Σ u v : List (Fin n), C1Front S u v => p.2.2.Filling readers' R.Perms) h) x) j =
      c1FrontRows ML T mat A hreaders ρ E.2.2 lab x (Fin.cast (congrArg (fun p => p.2.2.holes) h).symm j) := by
  subst h
  rfl

/-- **The lists of an arrangement read at an equal arrangement.** -/
theorem c1FrontTops_cast {D E : Σ u v : List (Fin n), C1Front S u v} (h : E = D) (lab : E.2.2.Local readers G)
    (j : Fin D.2.2.holes) :
    c1FrontTops D.2.2 (cast (congrArg (fun p : Σ u v : List (Fin n), C1Front S u v => p.2.2.Local readers G) h) lab) j =
      c1FrontTops E.2.2 lab (Fin.cast (congrArg (fun p => p.2.2.holes) h).symm j) := by
  subst h
  rfl

end Generic

/-! ## The keys of the discs of a key of Rule 1 -/

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

set_option quotPrecheck false
set_option hygiene false

/-- The section of the field of the letters. -/
local notation "𝐟" => rangeSection (routeLetters X).K
/-- The conjugation of the field of the letters. -/
local notation "𝐜" => starRingEnd (routeLetters X).K.K
/-- The lifted letters of the expansion of the run on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
/-- The readers of the letters of the untyped datum. -/
local notation "𝐫𝐝" => fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X (routeTyping X) (concExtra X)
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) l a
local notation "𝐦𝐌" => routeMatM (plusCore X (routeTyping X) (concExtra X)) 𝐟 𝐜
local notation "𝐀" => plusTwist X (routeTyping X) (concExtra X)
local notation "𝐚𝐜𝐭" => plusAct X (routeTyping X) (concExtra X)
local notation "𝐌" => plusML X (routeTyping X) (concExtra X)
local notation "𝐌𝐋" => plusMLs X (routeTyping X) (concExtra X)
local notation "𝐕" => ClassVariant D DL DR C
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐏" => (plusTDatum X (routeTyping X) (concExtra X)).Perms
/-- The discs of the keys. -/
local notation "𝐃" => Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))

variable {words : List GroupWordNode}
  (hid : (r₀ : Record) → (t : PlusClosedText X Cp r₀) → PlusTextTuple X r₀ t → ℕ → Fin (textLabelCount 𝐓𝐃))
  (frZ : (r₀ : Record) → (t : PlusClosedText X Cp r₀) → PlusDiscKey X → PlusTextTuple X r₀ t → ℕ → ∀ a, Fin (𝐫𝐝 a))
  (dfl : (r₀ : Record) → (t : PlusClosedText X Cp r₀) →
    (s : Fin (plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r₀) t.hE words).starts) →
      Fin (((plusTDatum X (routeTyping X) (concExtra X)).sortFrame (le_refl _) Finset.univ).size
        ((plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r₀) t.hE words).code s)))
  (cq : (r₀ : Record) → PlusClosedText X Cp r₀ → ℕ → Bool)

set_option maxHeartbeats 4000000 in
/-- **The value of the disc of a key with the colour summands summed**, at the labels a tuple names: the station row
of the expansion at its position with the readers at the colour turns replaced, read with mirrors, at the labels and
front numbers at the tuple. -/
theorem plusKeyDiscSum_val_of {r₀ : Record} {t : PlusClosedText X Cp r₀} {k : PlusDiscKey X}
    (hex : ∃ d : PlusDiscAtData X r₀ t, d.Valid (hid r₀ t) k) {z : PlusTextTuple X r₀ t} {ℓ : PlusTextLab X r₀ t}
    (hz : plusLab (runWs X Cp r₀) t.hE z = some ℓ) :
    (plusKeyDiscSum X hid frZ dfl cq r₀ t k (words := words)).val ℓ =
      stationRow (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) k.2.2.1
        ((𝐔).toMirrors (dropReads (fun i => cq r₀ t (i + hex.choose.o)) hex.choose.e))
        ((𝐔).labelsToMirrors _ (dropLab (fun i => cq r₀ t (i + hex.choose.o)) hex.choose.e (hex.choose.lab z)))
        (frontOfNums hex.choose.v (frZ r₀ t k z)) (frontOfNums_letters _ _) k.2.2.2 := by
  rw [plusKeyDiscSum_eq X hid frZ dfl cq hex, plusKeyDiscZOf_val]
  unfold plusDiscLabK plusFrontK
  rw [ofPlusLab_spec (runWs X Cp r₀) t.hE (plusDropData (cq r₀ t) hex.choose).lab _ hz,
    ofPlusLab_spec (runWs X Cp r₀) t.hE (frZ r₀ t k) _ hz]
  rfl

set_option maxHeartbeats 4000000 in
/-- **The top label of the disc of a key with the colour summands summed**, at the labels a tuple names: the top label
of the expansion at its position at the tuple. -/
theorem plusKeyDiscSum_top_of {r₀ : Record} {t : PlusClosedText X Cp r₀} {k : PlusDiscKey X}
    (hex : ∃ d : PlusDiscAtData X r₀ t, d.Valid (hid r₀ t) k) {z : PlusTextTuple X r₀ t} {ℓ : PlusTextLab X r₀ t}
    (hz : plusLab (runWs X Cp r₀) t.hE z = some ℓ) :
    plusKeyTopZ X (plusKeyDiscSum X hid frZ dfl cq (words := words)) (some ⟨r₀, t⟩) k ℓ =
      Expr.top hex.choose.e (hex.choose.lab z) := by
  change Expr.top ((𝐔).toMirrors (plusKeyDiscSum X hid frZ dfl cq r₀ t k (words := words)).expr)
    ((𝐔).labelsToMirrors _ ((plusKeyDiscSum X hid frZ dfl cq r₀ t k (words := words)).labK ℓ)) = _
  rw [plusKeyDiscSum_eq X hid frZ dfl cq hex]
  refine (Expr.top_labelsMap (G := 𝐏) (readers := 𝐫𝐝) (𝐔).embedIdx (𝐔).input_embedIdx (𝐔).output_embedIdx _ _).trans ?_
  change Expr.top (readsOn hex.choose.v) (readsLabN (𝐓𝐋𝐔) (𝐔).signature (𝐚𝐜𝐭) k.2.2.1 hex.choose.v
      (plusFrontK X frZ r₀ t k ℓ)) *
    (𝐚𝐜𝐭) (nodeTwist (𝐓𝐋𝐔).σ hex.choose.v hex.choose.v k.2.2.1)
      (Expr.top (dropReads (fun i => cq r₀ t (i + hex.choose.o)) hex.choose.e)
        (plusDiscLabK X (plusDropData (cq r₀ t) hex.choose) ℓ)) = _
  rw [top_readsLabN_plus, nodeTwist_self, plusAct_one, one_mul]
  unfold plusDiscLabK
  rw [ofPlusLab_spec (runWs X Cp r₀) t.hE (plusDropData (cq r₀ t) hex.choose).lab _ hz]
  exact top_dropLab _ _ _

set_option maxHeartbeats 8000000 in
/-- **The value and the top label of the key of the disc `j` of the body of a key of Rule 1** (Lemma 14.50, in the
proof of Lemma 14.36): let the expansion `eP` of a disc of Rule 1 with body `b` stand at the position `p` of the closed
expression (at the coordinate `oP`), let the expansion `eb₀` of its body with labels `lb₀` stand in it at
`[Step.compR]` (at the coordinate `ob`), let its factors have the fronts of
the items of the body, and let the front numbers of the keys be read at the coordinates `fvp` of their positions, those
of the discs of the body being given by the construction. Read the arrangement of `b` on `eb₀` with the readers at the
colour turns `Pb` replaced, with mirrors, at the labels of a tuple and the numbers of the front at the coordinates of
the key. Then the key of the disc `j` of the body, at its position `p ++ Step.compR :: path_j`, at the lift of the
arrangement and at the station `c`, has the station row of the disc `j` of the filling as its value, and the list of
the disc `j` as its top label, at the labels the tuple names. -/
theorem plusKeyDiscSum_c1_inner (r₀ : Record) (t : PlusClosedText X Cp r₀)
    (b : Body Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))))
    (p : List Step) {uP vP : List (Fin (𝐔).letters)} {eP : Expr (𝐔).signature uP vP}
    {labP : PlusTextTuple X r₀ t → Expr.Labels 𝐏 (𝐫𝐝) eP} {WP : List (Fin (𝐔).letters)} {oP : ℕ} {rP : Equiv.Perm 𝐕}
    (hd : DiscAt (𝐓𝐋𝐔).σ eP labP 1 t.E (plusRootLab (runWs X Cp r₀) t.hE (hid r₀ t)) p WP oP rP)
    {w v : List (Fin (𝐔).letters)} (eb₀ : Expr (𝐔).signature w v)
    (lb₀ : PlusTextTuple X r₀ t → Expr.Labels 𝐏 (𝐫𝐝) eb₀) {Wb : List (Fin (𝐔).letters)} {ob : ℕ}
    {rb : Equiv.Perm 𝐕}
    (hb : DiscAt (𝐓𝐋𝐔).σ eb₀ lb₀ rP eP labP [Step.compR] Wb ob rb)
    (Pb : ℕ → Bool) (hPb : ∀ i, Pb i = cq r₀ t (i + (ob + oP))) (hfit : BodyFits List.length b eb₀)
    (leaf : 𝐃 → Bool) (capV : List Step → 𝐃 → List ℕ) (N : PlusTextTuple X r₀ t → ℕ → ∀ a, Fin (𝐫𝐝 a))
    (fvp : List Step → List ℕ) (hfr : ∀ (k : PlusDiscKey X) z, frZ r₀ t k z = numsAt (N z) (fvp k.2.1))
    (hlook : ∀ y ∈ bodyFrontVarsOf List.length leaf capV (p ++ [Step.compR]) (fvp p) b, fvp y.1 = y.2)
    (ρ : Equiv.Perm 𝐕) (j : Fin (c1FrontOf b ((𝐔).toMirrors (dropReads Pb eb₀))).holes) (x : 𝐃 × List Step)
    (hx : (bodyDiscPaths b)[j.1]? = some x) (c : Fin (𝐌).blocks)
    (hexj : ∃ d : PlusDiscAtData X r₀ t, d.Valid (hid r₀ t)
      (x.1, p ++ Step.compR :: x.2, (c1FrontLifts (𝐓𝐋𝐔).σ ρ (c1FrontOf b ((𝐔).toMirrors (dropReads Pb eb₀))) j, c)))
    {z : PlusTextTuple X r₀ t} {ℓ : PlusTextLab X r₀ t} (hz : plusLab (runWs X Cp r₀) t.hE z = some ℓ) :
    (plusKeyDiscSum X hid frZ dfl cq r₀ t
        (x.1, p ++ Step.compR :: x.2, (c1FrontLifts (𝐓𝐋𝐔).σ ρ (c1FrontOf b ((𝐔).toMirrors (dropReads Pb eb₀))) j, c))
        (words := words)).val ℓ =
      c1FrontRows (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐡𝐫) ρ (c1FrontOf b ((𝐔).toMirrors (dropReads Pb eb₀)))
        (c1LocalOf b ((𝐔).toMirrors (dropReads Pb eb₀)) ((𝐔).labelsToMirrors _ (dropLab Pb eb₀ (lb₀ z)))
          (frontOfNums v (numsAt (N z) (fvp p))) (frontOfNums_letters _ _))
        (c1FillingOf b ((𝐔).toMirrors (dropReads Pb eb₀)) ((𝐔).labelsToMirrors _ (dropLab Pb eb₀ (lb₀ z)))) j c ∧
    plusKeyTopZ X (plusKeyDiscSum X hid frZ dfl cq (words := words)) (some ⟨r₀, t⟩)
        (x.1, p ++ Step.compR :: x.2, (c1FrontLifts (𝐓𝐋𝐔).σ ρ (c1FrontOf b ((𝐔).toMirrors (dropReads Pb eb₀))) j, c))
            ℓ =
      c1FrontTops (c1FrontOf b ((𝐔).toMirrors (dropReads Pb eb₀)))
        (c1LocalOf b ((𝐔).toMirrors (dropReads Pb eb₀)) ((𝐔).labelsToMirrors _ (dropLab Pb eb₀ (lb₀ z)))
          (frontOfNums v (numsAt (N z) (fvp p))) (frontOfNums_letters _ _)) j := by
  have hj := hexj.choose_spec.2
  -- the data of the key of the disc `j` stand in the expansion of the body at the position of the disc
  have hpath : p ++ Step.compR :: x.2 = (p ++ [Step.compR]) ++ x.2 := by simp
  have hd' : subAt t.E (plusRootLab (runWs X Cp r₀) t.hE (hid r₀ t)) p =
      some ⟨uP, vP, eP, labP⟩ := hd.subAt_eq
  have h0 : subAt t.E (plusRootLab (runWs X Cp r₀) t.hE (hid r₀ t)) (p ++ Step.compR :: x.2) =
      some ⟨hexj.choose.u, hexj.choose.v, hexj.choose.e, hexj.choose.lab⟩ := hj.subAt_eq
  have h2 : subAt t.E (plusRootLab (runWs X Cp r₀) t.hE (hid r₀ t)) ((p ++ [Step.compR]) ++ x.2) =
      subAt eb₀ lb₀ x.2 := by
    rw [subAt_append, subAt_append, hd', Option.bind_some, hb.subAt_eq, Option.bind_some]
  have hsub : subAt eb₀ lb₀ x.2 = some ⟨hexj.choose.u, hexj.choose.v, hexj.choose.e, hexj.choose.lab⟩ :=
    h2.symm.trans ((congrArg (fun r => subAt t.E (plusRootLab (runWs X Cp r₀) t.hE (hid r₀ t)) r) hpath).symm.trans h0)
  have hin := DiscAt.of_subAt (𝐓𝐋𝐔).σ x.2 eb₀ lb₀ rb _ _ hsub
  have hcomp := DiscAt.trans (DiscAt.trans hin hb) hd
  have hw1 : pathWO t.E (p ++ Step.compR :: x.2) =
      ((pathWO eb₀ x.2).1 ++ Wb ++ WP, (pathWO eb₀ x.2).2 + ob + oP) := by
    rw [hpath, List.append_assoc]
    exact hcomp.pathWO_eq
  have hw2 : pathWO t.E (p ++ Step.compR :: x.2) = (hexj.choose.W, hexj.choose.o) := hj.pathWO_eq
  have ho : hexj.choose.o = (pathWO eb₀ x.2).2 + ob + oP :=
    (congrArg Prod.snd (hw2.symm.trans hw1))
  -- the disc `j` of the arrangement
  have hfitM : BodyFits List.length b ((𝐔).toMirrors (dropReads Pb eb₀)) :=
    bodyFits_mapSig List.length _ _ _ b _ (bodyFits_dropReads List.length b eb₀ Pb hfit)
  obtain ⟨u', v', e', lab', W', o', fr', hdM, hl, hm, hz'⟩ := c1Front_hole (𝐓𝐋𝐔).σ List.length leaf capV ρ b
    ((𝐔).toMirrors (dropReads Pb eb₀)) (fun z => (𝐔).labelsToMirrors _ (dropLab Pb eb₀ (lb₀ z))) N (fvp p)
    (p ++ [Step.compR]) hfitM j x hx
  have hsM := hdM.subAt_eq
  have hsD := hin.subAt_dropReads Pb (fun i => cq r₀ t (i + hexj.choose.o)) (fun i => by
    rw [hPb, ho]
    congr 1
    omega)
  have hsM' := subAt_mapSig (G := 𝐏) (readers := 𝐫𝐝) (𝐔).embedIdx (𝐔).input_embedIdx (𝐔).output_embedIdx
    (dropReads Pb eb₀) (fun z => dropLab Pb eb₀ (lb₀ z)) x.2
  rw [hsD, Option.map_some] at hsM'
  have hsig := Option.some.inj (hsM.symm.trans hsM')
  have hlk := hlook _ hm
  obtain ⟨hf, hn, ht⟩ := hz' z
  clear hsM hsM' hsD
  cases hsig
  refine ⟨?_, ?_⟩
  · rw [plusKeyDiscSum_val_of X hid frZ dfl cq hexj hz]
    refine Eq.trans ?_ (c1FrontRows_of (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐡𝐫) ρ _ _ _ j _ _ _ (frontOfNums_letters _ _) hf hn c).symm
    refine stationRow_front_congr X _ _ ?_ _ _ c
    rw [hfr]
    change frontOfNums _ (numsAt (N z) (fvp (p ++ Step.compR :: x.2))) = _
    have e4 : fvp (p ++ Step.compR :: x.2) = fr'.take (dFrontLen List.length x.1) := by
      rw [hpath]
      exact hlk
    rw [e4]
    exact frontOfNums_numsAt_take _ _ _ (le_of_eq hl)
  · rw [plusKeyDiscSum_top_of X hid frZ dfl cq hexj hz]
    refine Eq.trans ?_ ht.symm
    exact ((Expr.top_labelsMap (G := 𝐏) (readers := 𝐫𝐝) (𝐔).embedIdx (𝐔).input_embedIdx (𝐔).output_embedIdx _
      _).trans (top_dropLab _ _ _)).symm

end SymPlGH.Paper.Section14Record
