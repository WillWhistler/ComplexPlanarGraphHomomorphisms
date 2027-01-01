module

public import SymPlGH.Evaluation.Odd.Record.Wire.WireMapLaws
public import SymPlGH.Evaluation.Odd.Record.ExprSignatureMap
public import SymPlGH.Evaluation.Odd.Record.MirrorDatum
public import SymPlGH.Evaluation.Odd.Record.Legs.Trees
public import SymPlGH.Evaluation.Odd.Record.Cap.CapLocalStep
public import SymPlGH.Evaluation.Odd.Record.CapsUse
public import SymPlGH.Evaluation.Odd.Record.Tree.TreeSelection

/-!
# The expressions of a datum in the datum with the wire letters adjoined

Lemma 15.17 (the wire letters adjoined to the datum, the old letters, coupons, cups and caps
unchanged), Lemma 13.25 (the plane expressions and their terms are read in coordinates).

The coupon types of `R` are coupon types of `R⁺ = R.adjoinWire W`: the coupons, then the cups and the caps of the old
letters (`wembCoupon`), with the embedded words (`input_wembCoupon`, `output_wembCoupon`) and the renumbered matrices
(`signatureMat_wembCoupon`). So every plane expression of `R` is a plane expression of `R⁺` on the embedded words
(`wembExpr`), with the same labels (`wembLabels`). The skeleton of an expression (`Expr.skel`) forgets the words and
the recasts and determines them (`Expr.heq_of_skel_eq`); through it the map is injective (`wembExpr_injective`), an
image has one preimage (`wembExpr_preimage_unique`), and the map commutes with the readers at every position
(`wembExpr_readAll`).

* The cups and the caps of the old letters read in `R⁺` are those of the embedded letters (`adjoinWire_map_ocup`,
  `adjoinWire_map_ocap`), and the term of an expression read in `R⁺` is the term of its image
  (`adjoinWire_map_termOf`).
* Tree states without grows, cap systems, cap systems with prescribed caps and natural cap systems are carried
  (`isFlatTreeState_wembExpr`, `isCapSystem_wembExpr`, `capsUse_wembExpr`, `capsNatural_wembExpr`).
* The window parameters at `R⁺`: the images (`IsWembImage`, `WembDom`) and the selection of pieces on an image by the
  readers of its preimage (`wembSel`, `wembSel_wembExpr`), which lies over the word (`wembSel_map`).
* The vertices of the image of a tree state without grows are those of the tree state with the letters moved
  (`treeVertices_wembExpr`), so on an image the pieces selected by the readers of `R⁺` are those that `wembSel`
  selects (`treeSel_eq_wembSel`, `treeSel_pieceOfTable_eq_wembSel`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open Bend (castExpr)

/-! ### The skeleton of an expression -/

/-- **The skeleton of a plane expression**: its constructors, the coupon types as numbers, the words of the
identities and the letters of the readers, and the middle word of every composite. -/
inductive ExprSkel (n : ℕ) where
  | coupon (k : ℕ)
  | id (w : List (Fin n))
  | read (a : Fin n)
  | comp (mid : List (Fin n)) (f g : ExprSkel n)
  | tensor (f g : ExprSkel n)

namespace ExprSkel

variable {n n' : ℕ}

/-- The input word of a skeleton over a signature. -/
def dom (S : CouponSignature n) : ExprSkel n → List (Fin n)
  | coupon k => if h : k < S.coupons then S.input ⟨k, h⟩ else []
  | id w => w
  | read a => [a]
  | comp _ f _ => dom S f
  | tensor f g => dom S f ++ dom S g

/-- The output word of a skeleton over a signature. -/
def cod (S : CouponSignature n) : ExprSkel n → List (Fin n)
  | coupon k => if h : k < S.coupons then S.output ⟨k, h⟩ else []
  | id w => w
  | read a => [a]
  | comp _ _ g => cod S g
  | tensor f g => cod S f ++ cod S g

/-- The skeleton along maps of the coupon numbers and of the letters. -/
def map (κ : ℕ → ℕ) (σ : Fin n → Fin n') : ExprSkel n → ExprSkel n'
  | coupon k => coupon (κ k)
  | id w => id (w.map σ)
  | read a => read (σ a)
  | comp mid f g => comp (mid.map σ) (map κ σ f) (map κ σ g)
  | tensor f g => tensor (map κ σ f) (map κ σ g)

/-- Mapping skeletons by injective maps is injective. -/
theorem map_injective {κ : ℕ → ℕ} {σ : Fin n → Fin n'} (hκ : Function.Injective κ) (hσ : Function.Injective σ) :
    Function.Injective (map κ σ) := by
  intro x
  induction x with
  | coupon k => intro y h; cases y <;> simp_all [map, hκ.eq_iff]
  | id w => intro y h; cases y <;> simp_all [map, List.map_injective_iff.mpr hσ |>.eq_iff]
  | read a => intro y h; cases y <;> simp_all [map, hσ.eq_iff]
  | comp mid f g ihf ihg =>
    intro y h
    cases y with
    | comp mid' f' g' =>
      simp only [map, comp.injEq] at h
      obtain ⟨h1, h2, h3⟩ := h
      rw [(List.map_injective_iff.mpr hσ) h1, ihf h2, ihg h3]
    | _ => simp [map] at h
  | tensor f g ihf ihg =>
    intro y h
    cases y with
    | tensor f' g' =>
      simp only [map, tensor.injEq] at h
      rw [ihf h.1, ihg h.2]
    | _ => simp [map] at h

end ExprSkel

namespace Expr

variable {n : ℕ} {S : CouponSignature n}

/-- **The skeleton of a plane expression.** -/
def skel : ∀ {u v : List (Fin n)}, Expr S u v → ExprSkel n
  | _, _, coupon k => .coupon k.val
  | _, _, id w => .id w
  | _, _, read a => .read a
  | _, _, comp (v := v) f g => .comp v (skel f) (skel g)
  | _, _, tensor f g => .tensor (skel f) (skel g)

/-- The domain of the skeleton of an expression is its source. -/
theorem skel_dom : ∀ {u v : List (Fin n)} (e : Expr S u v), ExprSkel.dom S (skel e) = u
  | _, _, coupon k => by simp [skel, ExprSkel.dom, k.2]
  | _, _, id _ => rfl
  | _, _, read _ => rfl
  | _, _, comp f _ => skel_dom f
  | _, _, tensor f g => by simp only [skel, ExprSkel.dom, skel_dom f, skel_dom g]

/-- The codomain of the skeleton of an expression is its target. -/
theorem skel_cod : ∀ {u v : List (Fin n)} (e : Expr S u v), ExprSkel.cod S (skel e) = v
  | _, _, coupon k => by simp [skel, ExprSkel.cod, k.2]
  | _, _, id _ => rfl
  | _, _, read _ => rfl
  | _, _, comp _ g => skel_cod g
  | _, _, tensor f g => by simp only [skel, ExprSkel.cod, skel_cod f, skel_cod g]

/-- Casting keeps the skeleton. -/
theorem skel_castExpr {u v u' v' : List (Fin n)} (hu : u = u') (hv : v = v') (e : Expr S u v) :
    skel (castExpr hu hv e) = skel e := by
  subst hu hv
  rfl

/-- **An expression is determined by its skeleton.** -/
theorem heq_of_skel_eq : ∀ {u v u' v' : List (Fin n)} (e : Expr S u v) (e' : Expr S u' v'),
    skel e = skel e' → HEq e e'
  | _, _, _, _, coupon k, coupon k', h => by
    have hk : k = k' := Fin.ext (by simpa [skel] using h)
    subst hk
    rfl
  | _, _, _, _, id w, id w', h => by
    have hw : w = w' := by simpa [skel] using h
    subst hw
    rfl
  | _, _, _, _, read a, read a', h => by
    have ha : a = a' := by simpa [skel] using h
    subst ha
    rfl
  | _, _, _, _, comp (v := v) f g, comp (v := v') f' g', h => by
    simp only [skel, ExprSkel.comp.injEq] at h
    obtain ⟨hv, hf, hg⟩ := h
    have hu := (skel_dom f).symm.trans ((congrArg (ExprSkel.dom S) hf).trans (skel_dom f'))
    have hw := (skel_cod g).symm.trans ((congrArg (ExprSkel.cod S) hg).trans (skel_cod g'))
    subst hv hu hw
    cases eq_of_heq (heq_of_skel_eq f f' hf)
    cases eq_of_heq (heq_of_skel_eq g g' hg)
    rfl
  | _, _, _, _, tensor f g, tensor f' g', h => by
    simp only [skel, ExprSkel.tensor.injEq] at h
    obtain ⟨hf, hg⟩ := h
    have hu := (skel_dom f).symm.trans ((congrArg (ExprSkel.dom S) hf).trans (skel_dom f'))
    have hv := (skel_cod f).symm.trans ((congrArg (ExprSkel.cod S) hf).trans (skel_cod f'))
    have hu' := (skel_dom g).symm.trans ((congrArg (ExprSkel.dom S) hg).trans (skel_dom g'))
    have hv' := (skel_cod g).symm.trans ((congrArg (ExprSkel.cod S) hg).trans (skel_cod g'))
    subst hu hv hu' hv'
    cases eq_of_heq (heq_of_skel_eq f f' hf)
    cases eq_of_heq (heq_of_skel_eq g g' hg)
    rfl
  | _, _, _, _, coupon _, id _, h | _, _, _, _, coupon _, read _, h | _, _, _, _, coupon _, comp _ _, h
  | _, _, _, _, coupon _, tensor _ _, h | _, _, _, _, id _, coupon _, h | _, _, _, _, id _, read _, h
  | _, _, _, _, id _, comp _ _, h | _, _, _, _, id _, tensor _ _, h | _, _, _, _, read _, coupon _, h
  | _, _, _, _, read _, id _, h | _, _, _, _, read _, comp _ _, h | _, _, _, _, read _, tensor _ _, h
  | _, _, _, _, comp _ _, coupon _, h | _, _, _, _, comp _ _, id _, h | _, _, _, _, comp _ _, read _, h
  | _, _, _, _, comp _ _, tensor _ _, h | _, _, _, _, tensor _ _, coupon _, h | _, _, _, _, tensor _ _, id _, h
  | _, _, _, _, tensor _ _, read _, h | _, _, _, _, tensor _ _, comp _ _, h => by simp [skel] at h

/-- Expressions with equal skeletons are equal. -/
theorem eq_of_skel_eq {u v : List (Fin n)} {e e' : Expr S u v} (h : skel e = skel e') : e = e' :=
  eq_of_heq (heq_of_skel_eq e e' h)

/-- Casting keeps the label type. -/
theorem labels_castExpr (G : Type) (readers : Fin n → ℕ) {a b u v : List (Fin n)} (ha : a = u) (hb : b = v)
    (e : Expr S a b) : Labels G readers (castExpr ha hb e) = Labels G readers e := by
  subst ha hb
  rfl

/-- The skeleton of a read step is the skeleton of the composed reader, or the skeleton when out of
range. -/
theorem skel_readStep {w : List (Fin n)} (q : ℕ) (t : Expr S [] w) :
    skel (Bend.readStep q t) = if hq : q < w.length then
      .comp (w.take q ++ [w[q]] ++ w.drop (q + 1)) (skel t)
        (.tensor (.tensor (.id (w.take q)) (.read w[q])) (.id (w.drop (q + 1))))
    else skel t := by
  unfold Bend.readStep
  split_ifs with hq
  · simp only [skel_castExpr, skel]
  · rfl

/-- The top label of a cast expression is the top label. -/
theorem top_castExpr_heq {G : Type} {readers : Fin n → ℕ} {a b u v : List (Fin n)} (ha : a = u) (hb : b = v)
    (e : Expr S a b) (ℓ : Labels G readers (castExpr ha hb e)) (ℓ' : Labels G readers e) (h : HEq ℓ ℓ') :
    top (castExpr ha hb e) ℓ = top e ℓ' := by
  subst ha hb
  cases h
  rfl

/-- Flat tree states are preserved along heterogeneous equality. -/
theorem isFlatTreeState_of_heq {w w' : List (Fin n)} {t : Expr S [] w} {t' : Expr S [] w'} (hw : w' = w)
    (h : HEq t' t) (ht : Bend.IsFlatTreeState t') : Bend.IsFlatTreeState t := by
  subst hw
  cases h
  exact ht

/-- A flat tree state composed with a heterogeneously equal read step is flat. -/
theorem isFlatTreeState_read_heq {W₀ W₁ : List (Fin n)} (s : Expr S [] W₀) (hs : Bend.IsFlatTreeState s)
    (l r : List (Fin n)) (a : Fin n) (hW₀ : W₀ = l ++ [a] ++ r) (hW₁ : W₁ = l ++ [a] ++ r) (X : Expr S W₀ W₁)
    (hX : HEq X (tensor (tensor (id (S := S) l) (read a)) (id r))) : Bend.IsFlatTreeState (comp s X) := by
  subst hW₀ hW₁
  cases hX
  exact Bend.IsFlatTreeState.read s hs

end Expr

/-! ### The vertices of a tree state under a renaming of the coupon types -/

namespace TreeVertex

variable {n n' : ℕ} {S : CouponSignature n} {S' : CouponSignature n'} {G : Type}

/-- **The vertex with its coupon type renamed.** -/
def mapC (f : Fin S.coupons → Fin S'.coupons) (x : TreeVertex S G) : TreeVertex S' G :=
  ⟨f x.coupon, x.labels, x.outputs, x.grownAt, x.twists⟩

/-- Relabelling coupons commutes with moving positions. -/
theorem movePositions_mapC (f : Fin S.coupons → Fin S'.coupons) (g : ℕ → ℕ) (x : TreeVertex S G) :
    (x.mapC f).movePositions g = (x.movePositions g).mapC f := rfl

/-- **The transport of the recorded slots commutes with the renaming** when the renamed coupon types have the output
letters renamed and the slot actions agree on them. -/
theorem transportBefore_mapC {act : G → Fin n → ℕ → ℕ} {act' : G → Fin n' → ℕ → ℕ} (σ : Fin n → Fin n')
    (f : Fin S.coupons → Fin S'.coupons) (hout : ∀ k, S'.output (f k) = (S.output k).map σ)
    (hact : ∀ g a i, act' g (σ a) i = act g a i) (L : ℕ) (g : G) (x : TreeVertex S G) :
    (x.mapC f).transportBefore act' L g = (x.transportBefore act L g).mapC f := by
  obtain ⟨k, labs, outs, gr, tw⟩ := x
  simp only [transportBefore, mapC, hout, List.getElem?_map, TreeVertex.mk.injEq, true_and, and_true]
  congr 1
  funext j o
  cases o with
  | none => rfl
  | some y =>
    simp only [Option.map_some]
    split_ifs
    · cases (S.output k)[j]? with
      | none => rfl
      | some a =>
        simp only [Option.map_some]
        rw [funext (hact g a)]
    · rfl

end TreeVertex

/-- The external reader slots of a list of vertices do not see the coupon types. -/
theorem treeReaderAt_mapC {n n' : ℕ} {S : CouponSignature n} {S' : CouponSignature n'} {G : Type}
    (f : Fin S.coupons → Fin S'.coupons) (vs : List (TreeVertex S G)) (q : ℕ) :
    treeReaderAt (vs.map (TreeVertex.mapC f)) q = treeReaderAt vs q := by
  simp only [treeReaderAt, List.flatMap_map]
  rfl

section Decast

variable {n : ℕ} {S : CouponSignature n} {G : Type} {readers : Fin n → ℕ} (act : G → Fin n → ℕ → ℕ)

/-- The tree vertices of a cast expression are those of the expression. -/
theorem treeVertices_castExpr {u v u' v' : List (Fin n)} (hu : u = u') (hv : v = v') (e : Expr S u v)
    (ℓ : Expr.Labels G readers e) (c : Expr.Labels G readers e = Expr.Labels G readers (castExpr hu hv e)) :
    treeVertices act (castExpr hu hv e) (cast c ℓ) = treeVertices act e ℓ := by
  subst hu hv
  rfl

/-- The step vertices of a cast layer are those of the layer. -/
theorem stepVertices_layer_castExpr (vs : List (TreeVertex S G)) (g : G) {L' R' a b a₁ b₁ A B : List (Fin n)}
    (Y : Expr S a b) (e3 : L' ++ a = a₁) (e4 : L' ++ b = b₁) (e1 : a₁ ++ R' = A) (e2 : b₁ ++ R' = B)
    (ℓ : Expr.Labels G readers (Expr.tensor (Expr.tensor (Expr.id L') Y) (Expr.id R')))
    (c2 : Expr.Labels G readers (Expr.tensor (Expr.id L') Y) =
      Expr.Labels G readers (castExpr e3 e4 (Expr.tensor (Expr.id L') Y)))
    (c1 : (G × Expr.Labels G readers (castExpr e3 e4 (Expr.tensor (Expr.id L') Y)) × G) =
      Expr.Labels G readers (castExpr e1 e2 (Expr.tensor (castExpr e3 e4 (Expr.tensor (Expr.id L') Y)) (Expr.id R')))) :
    stepVertices act vs g (castExpr e1 e2 (Expr.tensor (castExpr e3 e4 (Expr.tensor (Expr.id L') Y)) (Expr.id R')))
        (cast c1 (ℓ.1, cast c2 ℓ.2.1, ℓ.2.2)) =
      stepVertices act vs g (Expr.tensor (Expr.tensor (Expr.id L') Y) (Expr.id R')) ℓ := by
  subst e3 e4 e1 e2
  rfl

/-- The step vertices of a cast coupon layer are those of the layer. -/
theorem stepVertices_coupon_castExpr (vs : List (TreeVertex S G)) (g : G) {L' R' a b : List (Fin n)}
    (k : Fin S.coupons) (i : S.input k = a) (o : S.output k = b) (g0 g1 g2 g3 g4 : G)
    (c3 : G = Expr.Labels G readers (castExpr i o (Expr.coupon k))) :
    stepVertices act vs g (Expr.tensor (Expr.tensor (Expr.id L') (castExpr i o (Expr.coupon k))) (Expr.id R'))
        ((g0, (g1, g2, cast c3 g3), g4) :
          Expr.Labels G readers (Expr.tensor (Expr.tensor (Expr.id L') (castExpr i o (Expr.coupon k))) (Expr.id R'))) =
      stepVertices act vs g (Expr.tensor (Expr.tensor (Expr.id L') (Expr.coupon k)) (Expr.id R'))
        ((g0, (g1, g2, g3), g4) :
          Expr.Labels G readers (Expr.tensor (Expr.tensor (Expr.id L') (Expr.coupon k)) (Expr.id R'))) := by
  subst i o
  rfl

end Decast

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (W : R.WireLetters)

/-! ### The cups and caps of the old letters -/

/-- **The cup of an old letter is carried** to the cup of the embedded letter. -/
theorem adjoinWire_map_ocup (laws : R.Laws) (hW : W.Laws) (b : Fin R.letters) :
    adjoinWireMap W [] [b, R.dual b] (ocup laws b) = ocup (adjoinWire_laws laws hW) (wemb b) := by
  ext p q
  rfl

/-- **The cap of an old letter is carried** to the cap of the embedded letter. -/
theorem adjoinWire_map_ocap (laws : R.Laws) (hW : W.Laws) (b : Fin R.letters) :
    adjoinWireMap W [R.dual b, b] [] (ocap laws b) = ocap (adjoinWire_laws laws hW) (wemb b) := by
  ext p q
  rfl

/-! ### The coupon types of `R` among those of `R⁺` -/

/-- **The coupon types of `R` among those of `R⁺`**: the coupons, then the cups and the caps of the old letters. -/
def wembCoupon (k : Fin R.signature.coupons) : Fin (R.adjoinWire W).signature.coupons :=
  if h : k.val < R.coupons then ⟨k.val, by
    have := k.2; change k.val < R.coupons + (R.letters + 2) + (R.letters + 2); omega⟩
  else if h' : k.val < R.coupons + R.letters then ⟨k.val + 2, by
    have := k.2; change k.val + 2 < R.coupons + (R.letters + 2) + (R.letters + 2); omega⟩
  else ⟨k.val + 4, by
    have := k.2; change k.val + 4 < R.coupons + (R.letters + 2) + (R.letters + 2)
    change k.val < R.coupons + R.letters + R.letters at this; omega⟩

/-- The number of the image of a coupon type. -/
def wembCouponNat (k : ℕ) : ℕ := if k < R.coupons then k else if k < R.coupons + R.letters then k + 2 else k + 4

/-- The value of the embedded coupon is the embedded coupon code. -/
theorem wembCoupon_val (k : Fin R.signature.coupons) : (wembCoupon W k).val = wembCouponNat (R := R) k.val := by
  unfold wembCoupon wembCouponNat
  split_ifs <;> rfl

/-- The embedded coupon code is injective. -/
theorem wembCouponNat_injective : Function.Injective (wembCouponNat (R := R)) := by
  intro x y h
  unfold wembCouponNat at h
  split_ifs at h <;> omega

/-- The input of an embedded coupon is the embedded input. -/
theorem input_wembCoupon (k : Fin R.signature.coupons) :
    (R.adjoinWire W).signature.input (wembCoupon W k) = (R.signature.input k).map wemb := by
  have hk : k.val < R.coupons + R.letters + R.letters := k.2
  by_cases h : k.val < R.coupons
  · have hv : (wembCoupon W k).val = k.val := by rw [wembCoupon_val]; simp [wembCouponNat, h]
    have h₁ : (wembCoupon W k).val < (R.adjoinWire W).coupons := hv ▸ h
    rw [signature_input_lt (R := R.adjoinWire W) (k := wembCoupon W k) h₁,
      signature_input_lt (R := R) (k := k) h]
    show (R.couponIn ⟨(wembCoupon W k).val, h₁⟩).map wemb = _
    congr 2
    exact Fin.ext hv
  · by_cases h' : k.val < R.coupons + R.letters
    · have hv : (wembCoupon W k).val = k.val + 2 := by rw [wembCoupon_val]; simp [wembCouponNat, h, h']
      have h₁ : ¬ (wembCoupon W k).val < (R.adjoinWire W).coupons := by
        rw [hv]; change ¬ k.val + 2 < R.coupons; omega
      have h₂ : (wembCoupon W k).val < (R.adjoinWire W).coupons + (R.adjoinWire W).letters := by
        rw [hv]; change k.val + 2 < R.coupons + (R.letters + 2); omega
      rw [signature_input_cup (R.adjoinWire W) h₁ h₂, signature_input_cup R h h']
      rfl
    · have hv : (wembCoupon W k).val = k.val + 4 := by rw [wembCoupon_val]; simp [wembCouponNat, h, h']
      have h₁ : ¬ (wembCoupon W k).val < (R.adjoinWire W).coupons := by
        rw [hv]; change ¬ k.val + 4 < R.coupons; omega
      have h₂ : ¬ (wembCoupon W k).val < (R.adjoinWire W).coupons + (R.adjoinWire W).letters := by
        rw [hv]; change ¬ k.val + 4 < R.coupons + (R.letters + 2); omega
      rw [signature_input_cap (R.adjoinWire W) h₁ h₂, signature_input_cap R h h']
      have ha : (⟨(wembCoupon W k).val - (R.adjoinWire W).coupons - (R.adjoinWire W).letters, by
          have : (wembCoupon W k).val < (R.adjoinWire W).coupons + (R.adjoinWire W).letters +
            (R.adjoinWire W).letters := (wembCoupon W k).2; omega⟩ : Fin (R.adjoinWire W).letters) =
          wemb ⟨k.val - R.coupons - R.letters, by omega⟩ := by
        apply Fin.ext
        simp only [wemb, Fin.val_succ, hv]
        omega
      rw [ha]
      rfl

/-- The output of an embedded coupon is the embedded output. -/
theorem output_wembCoupon (k : Fin R.signature.coupons) :
    (R.adjoinWire W).signature.output (wembCoupon W k) = (R.signature.output k).map wemb := by
  have hk : k.val < R.coupons + R.letters + R.letters := k.2
  by_cases h : k.val < R.coupons
  · have hv : (wembCoupon W k).val = k.val := by rw [wembCoupon_val]; simp [wembCouponNat, h]
    have h₁ : (wembCoupon W k).val < (R.adjoinWire W).coupons := hv ▸ h
    rw [signature_output_lt (R := R.adjoinWire W) (k := wembCoupon W k) h₁,
      signature_output_lt (R := R) (k := k) h]
    show (R.couponOut ⟨(wembCoupon W k).val, h₁⟩).map wemb = _
    congr 2
    exact Fin.ext hv
  · by_cases h' : k.val < R.coupons + R.letters
    · have hv : (wembCoupon W k).val = k.val + 2 := by rw [wembCoupon_val]; simp [wembCouponNat, h, h']
      have h₁ : ¬ (wembCoupon W k).val < (R.adjoinWire W).coupons := by
        rw [hv]; change ¬ k.val + 2 < R.coupons; omega
      have h₂ : (wembCoupon W k).val < (R.adjoinWire W).coupons + (R.adjoinWire W).letters := by
        rw [hv]; change k.val + 2 < R.coupons + (R.letters + 2); omega
      rw [signature_output_cup (R.adjoinWire W) h₁ h₂, signature_output_cup R h h']
      have ha : (⟨(wembCoupon W k).val - (R.adjoinWire W).coupons, by omega⟩ : Fin (R.adjoinWire W).letters) =
          wemb ⟨k.val - R.coupons, by omega⟩ := by
        apply Fin.ext
        simp only [wemb, Fin.val_succ, hv]
        omega
      rw [ha]
      rfl
    · have hv : (wembCoupon W k).val = k.val + 4 := by rw [wembCoupon_val]; simp [wembCouponNat, h, h']
      have h₁ : ¬ (wembCoupon W k).val < (R.adjoinWire W).coupons := by
        rw [hv]; change ¬ k.val + 4 < R.coupons; omega
      have h₂ : ¬ (wembCoupon W k).val < (R.adjoinWire W).coupons + (R.adjoinWire W).letters := by
        rw [hv]; change ¬ k.val + 4 < R.coupons + (R.letters + 2); omega
      rw [signature_output_cap (R.adjoinWire W) h₁ h₂, signature_output_cap R h h']
      rfl

/-- Transported matrices are heterogeneously reindexed along the word equivalences. -/
theorem heq_submatrix_wordEquiv {a b a' b' : List (Fin R.letters)} (ha : a = a') (hb : b = b')
    {M : Matrix (WordIdx R.letterDim b) (WordIdx R.letterDim a) L.K}
    {M' : Matrix (WordIdx R.letterDim b') (WordIdx R.letterDim a') L.K} (h : HEq M M') :
    HEq (M.submatrix (W.wordEquiv b).symm (W.wordEquiv a).symm)
      (M'.submatrix (W.wordEquiv b').symm (W.wordEquiv a').symm) := by
  subst ha hb
  cases h
  rfl

/-- **The matrix of an image coupon type is the matrix of the coupon type, renumbered.** -/
theorem signatureMat_wembCoupon (k : Fin R.signature.coupons) :
    HEq ((R.adjoinWire W).signatureMat (wembCoupon W k))
      ((R.signatureMat k).submatrix (W.wordEquiv (R.signature.output k)).symm
        (W.wordEquiv (R.signature.input k)).symm) := by
  have hk : k.val < R.coupons + R.letters + R.letters := k.2
  by_cases h : k.val < R.coupons
  · have hv : (wembCoupon W k).val = k.val := by rw [wembCoupon_val]; simp [wembCouponNat, h]
    have h₁ : (wembCoupon W k).val < (R.adjoinWire W).coupons := hv ▸ h
    have hj : (⟨(wembCoupon W k).val, h₁⟩ : Fin R.coupons) = ⟨k.val, h⟩ := Fin.ext hv
    refine (signatureMat_lt (R.adjoinWire W) h₁).trans ((congr_arg_heq (fun j : Fin R.coupons =>
      (R.coupon j).submatrix (W.wordEquiv (R.couponOut j)).symm (W.wordEquiv (R.couponIn j)).symm) hj).trans ?_)
    exact heq_submatrix_wordEquiv W (signature_input_lt (R := R) (k := k) h).symm
      (signature_output_lt (R := R) (k := k) h).symm
      (signatureMat_lt R h).symm
  · by_cases h' : k.val < R.coupons + R.letters
    · have hv : (wembCoupon W k).val = k.val + 2 := by rw [wembCoupon_val]; simp [wembCouponNat, h, h']
      have h₁ : ¬ (wembCoupon W k).val < (R.adjoinWire W).coupons := by
        rw [hv]; change ¬ k.val + 2 < R.coupons; omega
      have h₂ : (wembCoupon W k).val < (R.adjoinWire W).coupons + (R.adjoinWire W).letters := by
        rw [hv]; change k.val + 2 < R.coupons + (R.letters + 2); omega
      have e1 := signatureMat_cup (R.adjoinWire W) h₁ h₂
      have hb : (⟨(wembCoupon W k).val - (R.adjoinWire W).coupons, by omega⟩ : Fin (R.adjoinWire W).letters) =
          wemb ⟨k.val - R.coupons, by omega⟩ := Fin.ext (by simp only [wemb, Fin.val_succ, hv]; omega)
      rw [hb] at e1
      have hcup : (R.adjoinWire W).cup (wemb ⟨k.val - R.coupons, by omega⟩) =
          (R.cup ⟨k.val - R.coupons, by omega⟩).submatrix
            (W.wordEquiv [⟨k.val - R.coupons, by omega⟩, R.dual ⟨k.val - R.coupons, by omega⟩]).symm
            (W.wordEquiv []).symm := by
        ext p q
        rfl
      exact e1.trans ((heq_of_eq hcup).trans (heq_submatrix_wordEquiv W (signature_input_cup R h h').symm
        (signature_output_cup R h h').symm (signatureMat_cup R h h').symm))
    · have hv : (wembCoupon W k).val = k.val + 4 := by rw [wembCoupon_val]; simp [wembCouponNat, h, h']
      have h₁ : ¬ (wembCoupon W k).val < (R.adjoinWire W).coupons := by
        rw [hv]; change ¬ k.val + 4 < R.coupons; omega
      have h₂ : ¬ (wembCoupon W k).val < (R.adjoinWire W).coupons + (R.adjoinWire W).letters := by
        rw [hv]; change ¬ k.val + 4 < R.coupons + (R.letters + 2); omega
      have e1 := signatureMat_cap (R.adjoinWire W) h₁ h₂
      have hb : (⟨(wembCoupon W k).val - (R.adjoinWire W).coupons - (R.adjoinWire W).letters, by
            have := (wembCoupon W k).2
            change (wembCoupon W k).val < (R.adjoinWire W).coupons + (R.adjoinWire W).letters +
              (R.adjoinWire W).letters at this
            omega⟩ : Fin (R.adjoinWire W).letters) = wemb ⟨k.val - R.coupons - R.letters, by omega⟩ :=
        Fin.ext (by simp only [wemb, Fin.val_succ, hv]; omega)
      rw [hb] at e1
      have hcap : (R.adjoinWire W).cap (wemb ⟨k.val - R.coupons - R.letters, by omega⟩) =
          (R.cap ⟨k.val - R.coupons - R.letters, by omega⟩).submatrix (W.wordEquiv []).symm
            (W.wordEquiv [R.dual ⟨k.val - R.coupons - R.letters, by omega⟩,
              ⟨k.val - R.coupons - R.letters, by omega⟩]).symm := by
        ext p q
        rfl
      exact e1.trans ((heq_of_eq hcap).trans (heq_submatrix_wordEquiv W (signature_input_cap R h h').symm
        (signature_output_cap R h h').symm (signatureMat_cap R h h').symm))

/-! ### The expressions along `wemb` -/

omit W in
/-- The letter embedding is injective. -/
theorem wemb_injective : Function.Injective (wemb : Fin R.letters → Fin (R.letters + 2)) :=
  fun _ _ h => Fin.succ_injective _ (Fin.succ_injective _ h)

/-- **An expression of `R` as an expression of `R⁺`** along `wemb`. -/
def wembExpr : ∀ {u v : List (Fin R.letters)}, Expr R.signature u v →
    Expr (R.adjoinWire W).signature (u.map wemb) (v.map wemb)
  | _, _, .coupon k => castExpr (input_wembCoupon W k) (output_wembCoupon W k) (.coupon (wembCoupon W k))
  | _, _, .id w => .id (w.map wemb)
  | _, _, .read a => .read (wemb a)
  | _, _, .comp f g => .comp (wembExpr f) (wembExpr g)
  | _, _, .tensor f g =>
      castExpr (List.map_append ..).symm (List.map_append ..).symm (.tensor (wembExpr f) (wembExpr g))

/-- **The labels of an expression of `R` are those of its image in `R⁺`.** -/
def wembLabels : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v),
    Expr.Labels R.Perms R.readerCount e ≃
      Expr.Labels (R.adjoinWire W).Perms (R.adjoinWire W).readerCount (wembExpr W e)
  | _, _, .coupon k => Equiv.cast (Expr.labels_castExpr _ _ _ _ (.coupon (wembCoupon W k))).symm
  | _, _, .id _ => Equiv.refl _
  | _, _, .read _ => Equiv.refl _
  | _, _, .comp f g => Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (wembLabels f) (wembLabels g))
  | _, _, .tensor f g => (Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (wembLabels f) (wembLabels g))).trans
      (Equiv.cast (Expr.labels_castExpr _ _ _ _ (.tensor (wembExpr W f) (wembExpr W g))).symm)

/-- The embedded labels of a composite are the pair of the embedded labels. -/
theorem wembLabels_comp {u v w : List (Fin R.letters)} (f : Expr R.signature u v) (g : Expr R.signature v w)
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp f g)) :
    wembLabels W (Expr.comp f g) ℓ = (ℓ.1, wembLabels W f ℓ.2.1, wembLabels W g ℓ.2.2) :=
  rfl

/-- **The skeleton of an image** is the skeleton of the expression along the maps of the coupon types and of
the letters. -/
theorem skel_wembExpr : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v),
    (wembExpr W e).skel = e.skel.map (wembCouponNat (R := R)) wemb
  | _, _, .coupon k => by
    simp only [wembExpr, Expr.skel_castExpr, Expr.skel, ExprSkel.map, wembCoupon_val]
  | _, _, .id _ => rfl
  | _, _, .read _ => rfl
  | _, _, .comp f g => by
    simp only [wembExpr, Expr.skel, ExprSkel.map, skel_wembExpr f, skel_wembExpr g]
  | _, _, .tensor f g => by
    simp only [wembExpr, Expr.skel_castExpr, Expr.skel, ExprSkel.map, skel_wembExpr f, skel_wembExpr g]

/-- Embedding commutes with read steps. -/
theorem wembExpr_readStep {w : List (Fin R.letters)} (q : ℕ) (t : Expr R.signature [] w) :
    wembExpr W (Bend.readStep q t) = Bend.readStep q (wembExpr W t) := by
  apply Expr.eq_of_skel_eq
  rw [skel_wembExpr, Expr.skel_readStep q t, Expr.skel_readStep q (wembExpr W t), skel_wembExpr]
  by_cases hq : q < w.length
  · have hq' : q < (w.map wemb).length := by simpa using hq
    simp only [hq, hq', ↓reduceDIte, ExprSkel.map, List.map_append, List.map_take, List.map_drop,
      List.getElem_map, List.map_cons, List.map_nil]
  · have hq' : ¬ q < (w.map wemb).length := by simpa using hq
    simp only [hq, hq', ↓reduceDIte]

/-- Embedding commutes with reading lists. -/
theorem wembExpr_readList {w : List (Fin R.letters)} :
    ∀ (qs : List ℕ) (t : Expr R.signature [] w),
      wembExpr W (Bend.readList qs t) = Bend.readList qs (wembExpr W t)
  | [], _ => rfl
  | q :: qs, t => by
    simp only [Bend.readList]
    rw [wembExpr_readList qs, wembExpr_readStep]

/-- **The readers at every position are carried.** -/
theorem wembExpr_readAll {w : List (Fin R.letters)} (t : Expr R.signature [] w) :
    wembExpr W (Bend.readAll t) = Bend.readAll (wembExpr W t) := by
  unfold Bend.readAll
  rw [wembExpr_readList, List.length_map]

/-! ### L6: the terms -/

/-- The embedded map commutes with resolution. -/
theorem adjoinWire_map_resolve {u v : List (Fin R.letters)} (Pi : Matrix (R.Reg × R.Reg) (R.Reg × R.Reg) L.K)
    (M : R.OMap u v) : adjoinWireMap W u v (Expr.resolve Pi M) = Expr.resolve Pi (adjoinWireMap W u v M) := by
  rw [adjoinWire_map_eq_submatrix, adjoinWire_map_eq_submatrix]
  unfold Expr.resolve
  ext p ⟨q₁, q₂⟩
  simp only [Matrix.submatrix_apply, Matrix.mul_apply]
  refine Fintype.sum_equiv (Equiv.prodCongr (Equiv.refl _) (W.wordEquiv u)) _ _ fun ⟨x₁, x₂⟩ => ?_
  simp [Matrix.kroneckerMap_apply, Matrix.one_apply, Equiv.eq_symm_apply]

/-- The embedded map of a completion is the reindexed completion. -/
theorem adjoinWire_map_ocomplete (laws : R.Laws) (hW : W.Laws) {u v : List (Fin R.letters)}
    (M : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim u) L.K) :
    adjoinWireMap W u v (ocomplete laws M) =
      ocomplete (adjoinWire_laws laws hW) (M.submatrix (W.wordEquiv v).symm (W.wordEquiv u).symm) := by
  rw [adjoinWire_map_eq_submatrix, ocomplete, ocomplete, ← completion_reindex, wordPassage_wemb laws hW u,
    wordPassage_wemb laws hW v]
  rfl

omit W in
/-- Terms of heterogeneously equal expressions are heterogeneously equal. -/
theorem termOf_castExpr_heq {R' : RecordDatum L} (laws' : R'.Laws) {a b u v : List (Fin R'.letters)}
    (ha : a = u) (hb : b = v) (e : Expr R'.signature a b)
    (ℓ : Expr.Labels R'.Perms R'.readerCount (castExpr ha hb e)) (ℓ' : Expr.Labels R'.Perms R'.readerCount e)
    (h : HEq ℓ ℓ') : HEq (Record.termOf R' laws' (castExpr ha hb e) ℓ) (Record.termOf R' laws' e ℓ') := by
  subst ha hb
  cases h
  rfl

omit W in
/-- Resolution respects transport up to heterogeneous equality. -/
theorem resolve_ocast_heq {R' : RecordDatum L} (Pi : Matrix (R'.Reg × R'.Reg) (R'.Reg × R'.Reg) L.K)
    {u v u' v' : List (Fin R'.letters)} (hu : u = u') (hv : v = v') (X : R'.OMap u v) :
    HEq (Expr.resolve Pi (ocast R' hu hv X)) (Expr.resolve Pi X) := by
  subst hu hv
  rfl

/-- **The term of an expression of `R` read in `R⁺` is the term of its image** at the corresponding labels. -/
theorem adjoinWire_map_termOf (laws : R.Laws) (hW : W.Laws) : ∀ {u v : List (Fin R.letters)}
    (e : Expr R.signature u v) (ℓ : Expr.Labels R.Perms R.readerCount e),
    adjoinWireMap W u v (Record.termOf R laws e ℓ) =
      Record.termOf (R.adjoinWire W) (adjoinWire_laws laws hW) (wembExpr W e) (wembLabels W e ℓ)
  | _, _, .coupon k, g => by
    have h1 : HEq (Record.termOf (R.adjoinWire W) (adjoinWire_laws laws hW) (wembExpr W (.coupon k))
        (wembLabels W (.coupon k) g))
        (Record.termOf (R.adjoinWire W) (adjoinWire_laws laws hW) (.coupon (wembCoupon W k)) g) :=
      termOf_castExpr_heq _ _ _ _ _ _ (cast_heq _ _)
    have h2 := Expr.completion_heq ((R.adjoinWire W).regAlgebra (adjoinWire_laws laws hW))
      (R.adjoinWire W).letterDim ((R.adjoinWire W).refPassage (adjoinWire_laws laws hW))
      (R.adjoinWire W).resolution g (input_wembCoupon W k) (output_wembCoupon W k) (signatureMat_wembCoupon W k)
    refine eq_of_heq (HEq.trans ?_ (h1.trans h2).symm)
    apply heq_of_eq
    change adjoinWireMap W _ _ (Expr.resolve (R.resolution g) (ocomplete laws (R.signatureMat k))) = _
    rw [adjoinWire_map_resolve, adjoinWire_map_ocomplete W laws hW]
    rfl
  | _, _, .id w, g => by
    change adjoinWireMap W w w (Expr.resolve (R.resolution g) (oid laws w)) =
      Expr.resolve ((R.adjoinWire W).resolution g) (oid (adjoinWire_laws laws hW) (w.map wemb))
    rw [adjoinWire_map_resolve, adjoinWire_map_oid laws hW]
    rfl
  | _, _, .read a, ℓ => by
    change adjoinWireMap W [a] [a] (Expr.resolve (R.resolution ℓ.1) (oreader laws a ℓ.2)) =
      Expr.resolve ((R.adjoinWire W).resolution ℓ.1) (oreader (adjoinWire_laws laws hW) (wemb a) ℓ.2)
    rw [adjoinWire_map_resolve, adjoinWire_map_oreader laws hW]
    rfl
  | _, _, .comp f g, ℓ => by
    change adjoinWireMap W _ _ (Expr.resolve (R.resolution ℓ.1)
        (ocomp laws (Record.termOf R laws g ℓ.2.2) (Record.termOf R laws f ℓ.2.1))) =
      Expr.resolve ((R.adjoinWire W).resolution ℓ.1) (ocomp (adjoinWire_laws laws hW)
        (Record.termOf (R.adjoinWire W) (adjoinWire_laws laws hW) (wembExpr W g) (wembLabels W g ℓ.2.2))
        (Record.termOf (R.adjoinWire W) (adjoinWire_laws laws hW) (wembExpr W f) (wembLabels W f ℓ.2.1)))
    rw [adjoinWire_map_resolve, adjoinWire_map_ocomp laws hW, adjoinWire_map_termOf laws hW f,
      adjoinWire_map_termOf laws hW g]
    rfl
  | _, _, .tensor (u := u) (v := v) (u' := u') (v' := v') f g, ℓ => by
    have h1 : HEq (Record.termOf (R.adjoinWire W) (adjoinWire_laws laws hW) (wembExpr W (.tensor f g))
        (wembLabels W (.tensor f g) ℓ))
        (Record.termOf (R.adjoinWire W) (adjoinWire_laws laws hW) (.tensor (wembExpr W f) (wembExpr W g))
          (ℓ.1, wembLabels W f ℓ.2.1, wembLabels W g ℓ.2.2)) :=
      termOf_castExpr_heq _ _ _ _ _ _ (cast_heq _ _)
    refine eq_of_heq (HEq.trans ?_ h1.symm)
    change HEq (adjoinWireMap W (u ++ u') (v ++ v') (Expr.resolve (R.resolution ℓ.1)
        (otensor laws (Record.termOf R laws f ℓ.2.1) (Record.termOf R laws g ℓ.2.2))))
      (Expr.resolve ((R.adjoinWire W).resolution ℓ.1) (otensor (adjoinWire_laws laws hW)
        (Record.termOf (R.adjoinWire W) (adjoinWire_laws laws hW) (wembExpr W f) (wembLabels W f ℓ.2.1))
        (Record.termOf (R.adjoinWire W) (adjoinWire_laws laws hW) (wembExpr W g) (wembLabels W g ℓ.2.2))))
    rw [adjoinWire_map_resolve, ← adjoinWire_map_termOf laws hW f, ← adjoinWire_map_termOf laws hW g,
      adjoinWire_map_otensor laws hW]
    exact (resolve_ocast_heq _ _ _ _).symm

/-! ### The shapes of the images -/

/-- Embedding keeps the arity. -/
theorem arity_wembExpr : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v),
    (wembExpr W e).arity = e.arity
  | _, _, .coupon k => by simp only [wembExpr, Bend.arity_castExpr]; rfl
  | _, _, .id _ => rfl
  | _, _, .read _ => rfl
  | _, _, .comp f g => by simp only [wembExpr, Expr.arity, arity_wembExpr f, arity_wembExpr g]
  | _, _, .tensor f g => by
    simp only [wembExpr, Bend.arity_castExpr, Expr.arity, arity_wembExpr f, arity_wembExpr g]

/-- The label at the root of an image is the label at the root of the expression. -/
theorem topLabel_wembExpr : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e),
    (R.adjoinWire W).topLabel (wembExpr W e) (wembLabels W e ℓ) = R.topLabel e ℓ
  | _, _, .coupon k, g => by
    rw [topLabel_eq_top, topLabel_eq_top]
    exact Expr.top_castExpr_heq _ _ _ _ _ (cast_heq _ _)
  | _, _, .id _, _ => rfl
  | _, _, .read _, _ => rfl
  | _, _, .comp _ _, _ => rfl
  | _, _, .tensor f g, ℓ => by
    rw [topLabel_eq_top, topLabel_eq_top]
    exact Expr.top_castExpr_heq _ _ (Expr.tensor (wembExpr W f) (wembExpr W g)) _
      (ℓ.1, wembLabels W f ℓ.2.1, wembLabels W g ℓ.2.2) (cast_heq _ _)

/-- The value at the unit of the term of an image is that of the expression, renumbered. -/
theorem termX_wembExpr (laws : R.Laws) (hW : W.Laws) {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e) :
    (R.adjoinWire W).termX (adjoinWire_laws laws hW) (wembExpr W e) (wembLabels W e ℓ) =
      (R.termX laws e ℓ).submatrix (renumRow (W.wordEquiv v).symm) (renumRow (W.wordEquiv u).symm) := by
  change atUnit _ (Record.termOf (R.adjoinWire W) (adjoinWire_laws laws hW) (wembExpr W e) (wembLabels W e ℓ)) =
    (atUnit _ (Record.termOf R laws e ℓ)).submatrix _ _
  rw [← adjoinWire_map_termOf W laws hW, adjoinWire_map_eq_submatrix, atUnit_reindex]
  rfl

/-- The term of an embedded expression vanishes exactly when the original term does. -/
theorem termX_wembExpr_ne_zero_iff (laws : R.Laws) (hW : W.Laws) {u v : List (Fin R.letters)}
    (e : Expr R.signature u v) (ℓ : Expr.Labels R.Perms R.readerCount e) :
    (R.adjoinWire W).termX (adjoinWire_laws laws hW) (wembExpr W e) (wembLabels W e ℓ) ≠ 0 ↔
      R.termX laws e ℓ ≠ 0 := by
  rw [termX_wembExpr W laws hW]
  constructor
  · intro h h0
    exact h (by rw [h0]; ext; simp)
  · intro h h0
    apply h
    ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
    have := congrFun (congrFun h0 (p₁, W.wordEquiv v p₂)) (q₁, W.wordEquiv u q₂)
    simpa using this

omit W in
/-- The composite of `rest` after a layer heterogeneously equal to `Y` padded by identities is cap
    natural exactly when `Y` has arity one with top label one on its nonzero terms and `rest` is
    cap natural. -/
theorem capsNatural_comp_heq (laws : R.Laws) {W₀ W₁ w' l u v r : List (Fin R.letters)}
    (X : Expr R.signature W₀ W₁) (rest : Expr R.signature W₁ w') (Y : Expr R.signature u v)
    (hW₀ : W₀ = l ++ u ++ r) (hW₁ : W₁ = l ++ v ++ r)
    (hX : HEq X (Expr.tensor (Expr.tensor (Expr.id l) Y) (Expr.id r))) :
    R.CapsNatural laws (Expr.comp X rest) ↔
      (Expr.arity Y = 1 ∧ ∀ lab, R.termX laws Y lab ≠ 0 → R.topLabel Y lab = 1) ∧ R.CapsNatural laws rest := by
  subst hW₀ hW₁
  cases hX
  rfl

omit W in
/-- Cap use is preserved by composing with a cap step. -/
theorem capsUse_cap_heq {P : Fin R.signature.coupons → Prop} {W₀ W₁ : List (Fin R.letters)}
    (X : Expr R.signature W₀ W₁) (rest : Expr R.signature W₁ []) (l r : List (Fin R.letters))
    (k : Fin R.signature.coupons) (hk : R.signature.output k = []) (hW₀ : W₀ = l ++ R.signature.input k ++ r)
    (hW₁ : W₁ = l ++ [] ++ r)
    (hX : HEq X (Expr.tensor (Expr.tensor (Expr.id l) (castExpr rfl hk (Expr.coupon k))) (Expr.id r)))
    (hP : P k) (hr : R.CapsUse P rest) : R.CapsUse P (Expr.comp X rest) := by
  subst hW₀ hW₁
  cases hX
  exact CapsUse.cap k hk rest hP hr

/-- An embedded coupon with empty original output has empty output. -/
theorem output_wembCoupon_eq_nil {k : Fin R.signature.coupons} (hk : R.signature.output k = []) :
    (R.adjoinWire W).signature.output (wembCoupon W k) = [] := by
  rw [output_wembCoupon, hk]
  rfl

/-- An embedded coupon with empty original input has empty input. -/
theorem input_wembCoupon_eq_nil {k : Fin R.signature.coupons} (hk : R.signature.input k = []) :
    (R.adjoinWire W).signature.input (wembCoupon W k) = [] := by
  rw [input_wembCoupon, hk]
  rfl

/-- The image of a cap layer is the cap layer of the image coupon. -/
theorem wembExpr_capLayer_heq (l r : List (Fin R.letters)) {k : Fin R.signature.coupons}
    (hk : R.signature.output k = []) :
    HEq (wembExpr W (Expr.tensor (Expr.tensor (Expr.id l)
        (hk ▸ Expr.coupon k : Expr R.signature (R.signature.input k) [])) (Expr.id r)))
      (Expr.tensor (Expr.tensor (Expr.id (l.map wemb))
        (castExpr rfl (output_wembCoupon_eq_nil W hk) (Expr.coupon (wembCoupon W k)))) (Expr.id (r.map wemb))) := by
  apply Expr.heq_of_skel_eq
  rw [Legs.eqRec_cod_eq_castExpr]
  simp only [skel_wembExpr, Expr.skel, Expr.skel_castExpr, ExprSkel.map, wembCoupon_val]

/-- The image of a layer of a tree state inserting a state is the layer of the image coupon. -/
theorem wembExpr_insertLayer_heq (l r : List (Fin R.letters)) {k : Fin R.signature.coupons}
    (h : R.signature.input k = []) :
    HEq (wembExpr W (Expr.tensor (Expr.tensor (Expr.id l)
        (h ▸ Expr.coupon k : Expr R.signature [] (R.signature.output k))) (Expr.id r)))
      (Expr.tensor (Expr.tensor (Expr.id (l.map wemb))
        (castExpr (input_wembCoupon_eq_nil W h) rfl (Expr.coupon (wembCoupon W k)))) (Expr.id (r.map wemb))) := by
  apply Expr.heq_of_skel_eq
  rw [Legs.eqRec_dom_eq_castExpr]
  simp only [skel_wembExpr, Expr.skel, Expr.skel_castExpr, ExprSkel.map, wembCoupon_val]

/-- **The tree states without grows are carried.** -/
theorem isFlatTreeState_wembExpr {w : List (Fin R.letters)} {t : Expr R.signature [] w}
    (ht : Bend.IsFlatTreeState t) : Bend.IsFlatTreeState (wembExpr W t) := by
  induction ht with
  | state k h =>
    refine Expr.isFlatTreeState_of_heq (output_wembCoupon W k) ?_
      (Bend.IsFlatTreeState.state (wembCoupon W k) (input_wembCoupon_eq_nil W h))
    apply Expr.heq_of_skel_eq
    rw [Legs.eqRec_dom_eq_castExpr, Legs.eqRec_dom_eq_castExpr]
    simp only [skel_wembExpr, Expr.skel, Expr.skel_castExpr, ExprSkel.map, wembCoupon_val]
  | @insert l r s k h _ ih =>
    exact Legs.flat_insert_heq (wembExpr W s) ih (l.map wemb) (r.map wemb) (wembCoupon W k)
      (input_wembCoupon_eq_nil W h) (by simp) (by rw [output_wembCoupon]; simp) _
      (wembExpr_insertLayer_heq W l r h)
  | @read l r a s _ ih =>
    exact Expr.isFlatTreeState_read_heq (wembExpr W s) ih (l.map wemb) (r.map wemb) (wemb a) (by simp) (by simp) _
      (Expr.heq_of_skel_eq _ _ (by simp only [skel_wembExpr, Expr.skel, ExprSkel.map]))
  | juxtapose s s' _ _ ih ih' =>
    exact Expr.isFlatTreeState_of_heq (List.map_append ..).symm (Legs.castExpr_heq _ _ _).symm
      (Bend.IsFlatTreeState.juxtapose _ _ ih ih')

/-- **The cap systems are carried.** -/
theorem isCapSystem_wembExpr {w : List (Fin R.letters)} {c : Expr R.signature w []} (hc : IsCapSystem c) :
    IsCapSystem (wembExpr W c) := by
  induction hc with
  | done => exact IsCapSystem.done
  | @cap l r k hk rest _ ih =>
    exact Legs.cap_heq (wembExpr W _) (wembExpr W rest) (l.map wemb) (r.map wemb) (wembCoupon W k)
      (output_wembCoupon_eq_nil W hk) (by rw [input_wembCoupon]; simp) (by simp) (wembExpr_capLayer_heq W l r hk) ih

/-- **The cap systems with prescribed cap coupons are carried**, along a prescription at `R⁺` that holds at the
images of the prescribed coupons. -/
theorem capsUse_wembExpr {P : Fin R.signature.coupons → Prop} {Q : Fin (R.adjoinWire W).signature.coupons → Prop}
    (hPQ : ∀ k, P k → Q (wembCoupon W k)) {w : List (Fin R.letters)} {c : Expr R.signature w []}
    (hc : R.CapsUse P c) : (R.adjoinWire W).CapsUse Q (wembExpr W c) := by
  induction hc with
  | done => exact CapsUse.done
  | @cap l r k hk rest hPk _ ih =>
    exact capsUse_cap_heq (wembExpr W _) (wembExpr W rest) (l.map wemb) (r.map wemb) (wembCoupon W k)
      (output_wembCoupon_eq_nil W hk) (by rw [input_wembCoupon]; simp) (by simp) (wembExpr_capLayer_heq W l r hk)
      (hPQ k hPk) ih

/-- **The natural cap systems are carried.** -/
theorem capsNatural_wembExpr (laws : R.Laws) (hW : W.Laws) {w : List (Fin R.letters)} {c : Expr R.signature w []}
    (hc : IsCapSystem c) (h : R.CapsNatural laws c) :
    (R.adjoinWire W).CapsNatural (adjoinWire_laws laws hW) (wembExpr W c) := by
  revert h
  induction hc with
  | done => intro _; exact trivial
  | @cap l r k hk rest _ ih =>
    intro h
    obtain ⟨⟨ha, hX⟩, hrest⟩ := h
    refine (capsNatural_comp_heq (adjoinWire_laws laws hW) (wembExpr W _) (wembExpr W rest)
      (wembExpr W (hk ▸ Expr.coupon k : Expr R.signature (R.signature.input k) [])) (l := l.map wemb)
      (r := r.map wemb) (by simp) (by simp)
      ?_).mpr ⟨⟨(arity_wembExpr W _).trans ha, fun lab hlab => ?_⟩, ih hrest⟩
    · exact Expr.heq_of_skel_eq _ _ (by simp only [skel_wembExpr, Expr.skel, ExprSkel.map])
    · obtain ⟨lab, rfl⟩ := (wembLabels W _).surjective lab
      rw [topLabel_wembExpr]
      exact hX lab ((termX_wembExpr_ne_zero_iff W laws hW _ lab).mp hlab)

/-! ### The images and the window parameters at `R⁺` -/

/-- **The preimage is unique.** -/
theorem wembExpr_preimage_unique {u₁ v₁ u₂ v₂ : List (Fin R.letters)} {u v : List (Fin (R.letters + 2))}
    (hu₁ : u₁.map wemb = u) (hv₁ : v₁.map wemb = v) (hu₂ : u₂.map wemb = u) (hv₂ : v₂.map wemb = v)
    (m₁ : Expr R.signature u₁ v₁) (m₂ : Expr R.signature u₂ v₂)
    (h : castExpr hu₁ hv₁ (wembExpr W m₁) = castExpr hu₂ hv₂ (wembExpr W m₂)) :
    u₁ = u₂ ∧ v₁ = v₂ ∧ HEq m₁ m₂ := by
  have h' := congrArg Expr.skel h
  simp only [Expr.skel_castExpr, skel_wembExpr] at h'
  have hs := ExprSkel.map_injective (wembCouponNat_injective (R := R)) wemb_injective h'
  exact ⟨(Expr.skel_dom m₁).symm.trans ((congrArg (ExprSkel.dom R.signature) hs).trans (Expr.skel_dom m₂)),
    (Expr.skel_cod m₁).symm.trans ((congrArg (ExprSkel.cod R.signature) hs).trans (Expr.skel_cod m₂)),
    Expr.heq_of_skel_eq m₁ m₂ hs⟩

/-- **The domain of the window states at `R⁺`**: the images of the shaped inputs of `R`, a tree state without grows
and a natural cap system whose caps satisfy `P`, on one word. -/
def WembDom (laws : R.Laws) (P : Fin R.signature.coupons → Prop) {w : List (Fin (R.letters + 2))}
    (t : Expr (R.adjoinWire W).signature [] w) (c : Expr (R.adjoinWire W).signature w []) : Prop :=
  ∃ (w₀ : List (Fin R.letters)) (t₀ : Expr R.signature [] w₀) (c₀ : Expr R.signature w₀ []) (hw : w₀.map wemb = w),
    castExpr rfl hw (wembExpr W t₀) = t ∧ castExpr hw rfl (wembExpr W c₀) = c ∧ Bend.IsFlatTreeState t₀ ∧
      IsCapSystem c₀ ∧ R.CapsNatural laws c₀ ∧ R.CapsUse P c₀

/-- The embedded tree state and cap system are in the embedded domain. -/
theorem wembDom_wembExpr (laws : R.Laws) (P : Fin R.signature.coupons → Prop) {w : List (Fin R.letters)}
    {t : Expr R.signature [] w} {c : Expr R.signature w []} (ht : Bend.IsFlatTreeState t) (hc : IsCapSystem c)
    (hn : R.CapsNatural laws c) (hP : R.CapsUse P c) : WembDom W laws P (wembExpr W t) (wembExpr W c) :=
  ⟨w, t, c, rfl, rfl, rfl, ht, hc, hn, hP⟩

/-- **The inputs of the domain are shaped at `R⁺`**: a tree state without grows and a natural cap system whose caps
satisfy a prescription `Q` holding at the images of the coupons of `P`. -/
theorem shapes_of_wembDom (laws : R.Laws) (hW : W.Laws) {P : Fin R.signature.coupons → Prop}
    {Q : Fin (R.adjoinWire W).signature.coupons → Prop} (hPQ : ∀ k, P k → Q (wembCoupon W k))
    {w : List (Fin (R.letters + 2))} {t : Expr (R.adjoinWire W).signature [] w}
    {c : Expr (R.adjoinWire W).signature w []} (h : WembDom W laws P t c) :
    Bend.IsFlatTreeState t ∧ IsCapSystem c ∧ (R.adjoinWire W).CapsNatural (adjoinWire_laws laws hW) c ∧
      (R.adjoinWire W).CapsUse Q c := by
  obtain ⟨w₀, t₀, c₀, hw, rfl, rfl, ht₀, hc₀, hn₀, hP₀⟩ := h
  subst hw
  exact ⟨isFlatTreeState_wembExpr W ht₀, isCapSystem_wembExpr W hc₀, capsNatural_wembExpr W laws hW hc₀ hn₀,
    capsUse_wembExpr W hPQ hP₀⟩

/-- The preimages of a tree state of `R⁺`: the tree states of `R` whose image it is. -/
def WembPre {w : List (Fin (R.letters + 2))} (m : Expr (R.adjoinWire W).signature [] w)
    (x : Σ v : List (Fin R.letters), Expr R.signature [] v) : Prop :=
  ∃ hv : x.1.map wemb = w, castExpr rfl hv (wembExpr W x.2) = m

/-- Embedding preimages are unique. -/
theorem wembPre_unique {w : List (Fin (R.letters + 2))} {m : Expr (R.adjoinWire W).signature [] w}
    {x y : Σ v : List (Fin R.letters), Expr R.signature [] v} (hx : WembPre W m x) (hy : WembPre W m y) :
    x = y := by
  obtain ⟨v₁, m₁⟩ := x
  obtain ⟨v₂, m₂⟩ := y
  obtain ⟨hv₁, h₁⟩ := hx
  obtain ⟨hv₂, h₂⟩ := hy
  obtain ⟨-, hv, hm⟩ := wembExpr_preimage_unique W rfl hv₁ rfl hv₂ m₁ m₂ (h₁.trans h₂.symm)
  subst hv
  cases hm
  rfl

/-- The labels of an embedding preimage are the labels of its embedding. -/
theorem labels_wembPre {w : List (Fin (R.letters + 2))} {m : Expr (R.adjoinWire W).signature [] w}
    {x : Σ v : List (Fin R.letters), Expr R.signature [] v} (hx : WembPre W m x) :
    Expr.Labels (R.adjoinWire W).Perms (R.adjoinWire W).readerCount m =
      Expr.Labels (R.adjoinWire W).Perms (R.adjoinWire W).readerCount (wembExpr W x.2) := by
  obtain ⟨hv, rfl⟩ := hx
  exact Expr.labels_castExpr _ _ _ _ _

/-- **The selection at `R⁺`**: on the image of a tree state of `R`, the pieces the readers of the tree state
select (`treeSel` of `R`), the empty word off the images. -/
def wembSel {p : ℕ} (pieceOf : Fin R.letters → List ℕ → Fin p) {w : List (Fin (R.letters + 2))}
    (m : Expr (R.adjoinWire W).signature [] w)
    (ℓ : Expr.Labels (R.adjoinWire W).Perms (R.adjoinWire W).readerCount m) : List (Fin p) :=
  haveI := Classical.propDecidable (∃ x, WembPre W m x)
  if h : ∃ x, WembPre W m x then
    treeSel R.slotAct pieceOf h.choose.2 ((wembLabels W h.choose.2).symm (cast (labels_wembPre W h.choose_spec) ℓ))
  else []

/-- The tree selection of an embedding preimage is the selection of the original. -/
theorem treeSel_wembPre_congr {p : ℕ} (pieceOf : Fin R.letters → List ℕ → Fin p) {T : Type}
    {x y : Σ v : List (Fin R.letters), Expr R.signature [] v} (hxy : x = y)
    (hc₁ : T = Expr.Labels (R.adjoinWire W).Perms (R.adjoinWire W).readerCount (wembExpr W x.2))
    (hc₂ : T = Expr.Labels (R.adjoinWire W).Perms (R.adjoinWire W).readerCount (wembExpr W y.2)) (ℓ : T) :
    treeSel R.slotAct pieceOf x.2 ((wembLabels W x.2).symm (cast hc₁ ℓ)) =
      treeSel R.slotAct pieceOf y.2 ((wembLabels W y.2).symm (cast hc₂ ℓ)) := by
  subst hxy
  rfl

/-- The selection at a preimage. -/
theorem wembSel_eq {p : ℕ} (pieceOf : Fin R.letters → List ℕ → Fin p) {w : List (Fin (R.letters + 2))}
    (m : Expr (R.adjoinWire W).signature [] w)
    (ℓ : Expr.Labels (R.adjoinWire W).Perms (R.adjoinWire W).readerCount m)
    {x : Σ v : List (Fin R.letters), Expr R.signature [] v} (hx : WembPre W m x) :
    wembSel W pieceOf m ℓ = treeSel R.slotAct pieceOf x.2 ((wembLabels W x.2).symm (cast (labels_wembPre W hx) ℓ)) := by
  have h : ∃ x, WembPre W m x := ⟨x, hx⟩
  unfold wembSel
  simp only [h, ↓reduceDIte]
  exact treeSel_wembPre_congr W pieceOf (wembPre_unique W h.choose_spec hx) _ _ ℓ

/-- The selection of an image is the selection of the expression. -/
theorem wembSel_wembExpr {p : ℕ} (pieceOf : Fin R.letters → List ℕ → Fin p) {w : List (Fin R.letters)}
    (m : Expr R.signature [] w) (ℓ : Expr.Labels R.Perms R.readerCount m) :
    wembSel W pieceOf (wembExpr W m) (wembLabels W m ℓ) = treeSel R.slotAct pieceOf m ℓ := by
  rw [wembSel_eq W pieceOf (wembExpr W m) (wembLabels W m ℓ) (x := ⟨w, m⟩) ⟨rfl, rfl⟩]
  simp only [cast_eq, Equiv.symm_apply_apply]

/-! ### The selection at `R⁺` on the images of the tree states -/

/-- A step through the image of a layer `1_l ⊗ Y ⊗ 1_r` is a step through the layer of the image of `Y`. -/
theorem stepVertices_wembExpr_layer (act : R.Perms → Fin (R.letters + 2) → ℕ → ℕ)
    (vs : List (TreeVertex (R.adjoinWire W).signature R.Perms)) (g : R.Perms) (l r : List (Fin R.letters))
    {u v : List (Fin R.letters)} (Y : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.tensor (Expr.tensor (Expr.id l) Y) (Expr.id r))) :
    stepVertices act vs g
        (wembExpr W (Expr.tensor (Expr.tensor (Expr.id l) Y) (Expr.id r)))
        (wembLabels W (Expr.tensor (Expr.tensor (Expr.id l) Y) (Expr.id r)) ℓ) =
      stepVertices act vs g (Expr.tensor (Expr.tensor (Expr.id (l.map wemb)) (wembExpr W Y)) (Expr.id (r.map wemb)))
        ((ℓ.1, (ℓ.2.1.1, ℓ.2.1.2.1, wembLabels W Y ℓ.2.1.2.2), ℓ.2.2) :
          Expr.Labels (R.adjoinWire W).Perms (R.adjoinWire W).readerCount
            (Expr.tensor (Expr.tensor (Expr.id (l.map wemb)) (wembExpr W Y)) (Expr.id (r.map wemb)))) :=
  stepVertices_layer_castExpr (L' := l.map wemb) (R' := r.map wemb) act vs g (wembExpr W Y) _ _ _ _
    ((ℓ.1, (ℓ.2.1.1, ℓ.2.1.2.1, wembLabels W Y ℓ.2.1.2.2), ℓ.2.2) :
      Expr.Labels (R.adjoinWire W).Perms (R.adjoinWire W).readerCount
        (Expr.tensor (Expr.tensor (Expr.id (l.map wemb)) (wembExpr W Y)) (Expr.id (r.map wemb)))) _ _

/-- **The step through the image of a layer inserting a state is the renamed step.** -/
theorem stepVertices_wembExpr_insert (vs : List (TreeVertex R.signature R.Perms)) (g : R.Perms)
    (l r : List (Fin R.letters)) (k : Fin R.signature.coupons) (hk : R.signature.input k = [])
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.tensor (Expr.tensor (Expr.id l) (Expr.coupon k)) (Expr.id r))) :
    stepVertices (R.adjoinWire W).slotAct (vs.map (TreeVertex.mapC (wembCoupon W))) g
        (wembExpr W (Expr.tensor (Expr.tensor (Expr.id l) (Expr.coupon k)) (Expr.id r)))
        (wembLabels W (Expr.tensor (Expr.tensor (Expr.id l) (Expr.coupon k)) (Expr.id r)) ℓ) =
      (stepVertices R.slotAct vs g (Expr.tensor (Expr.tensor (Expr.id l) (Expr.coupon k)) (Expr.id r)) ℓ).map
        (TreeVertex.mapC (wembCoupon W)) := by
  rw [stepVertices_wembExpr_layer W]
  refine (stepVertices_coupon_castExpr (R.adjoinWire W).slotAct _ g (wembCoupon W k) (input_wembCoupon W k)
    (output_wembCoupon W k) ℓ.1 ℓ.2.1.1 ℓ.2.1.2.1 ℓ.2.1.2.2 ℓ.2.2 _).trans ?_
  have hlen : ((R.adjoinWire W).signature.output (wembCoupon W k)).length = (R.signature.output k).length := by
    rw [output_wembCoupon, List.length_map]
  rw [stepVertices_insert _ _ _ (wembCoupon W k) (input_wembCoupon_eq_nil W hk),
    stepVertices_insert _ _ _ k hk, List.map_append, List.map_map, List.map_map, List.length_map, hlen]
  congr 1
  refine List.map_congr_left fun x _ => ?_
  simp only [Function.comp_def]
  rw [TreeVertex.transportBefore_mapC (act := R.slotAct) (act' := (R.adjoinWire W).slotAct) wemb (wembCoupon W)
    (output_wembCoupon W) (fun _ _ _ => rfl), TreeVertex.movePositions_mapC]

/-- **The step through the image of a reader layer is the renamed step.** -/
theorem stepVertices_wembExpr_read (vs : List (TreeVertex R.signature R.Perms)) (g : R.Perms)
    (l r : List (Fin R.letters)) (a : Fin R.letters)
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.tensor (Expr.tensor (Expr.id l) (Expr.read a)) (Expr.id r))) :
    stepVertices (R.adjoinWire W).slotAct (vs.map (TreeVertex.mapC (wembCoupon W))) g
        (wembExpr W (Expr.tensor (Expr.tensor (Expr.id l) (Expr.read a)) (Expr.id r)))
        (wembLabels W (Expr.tensor (Expr.tensor (Expr.id l) (Expr.read a)) (Expr.id r)) ℓ) =
      (stepVertices R.slotAct vs g (Expr.tensor (Expr.tensor (Expr.id l) (Expr.read a)) (Expr.id r)) ℓ).map
        (TreeVertex.mapC (wembCoupon W)) := by
  rw [stepVertices_wembExpr_layer W]
  show (vs.map (TreeVertex.mapC (wembCoupon W))).map (fun x => x.readAt (l.map wemb).length ℓ.2.1.2.2.2.val) =
    (vs.map fun x => x.readAt l.length ℓ.2.1.2.2.2.val).map (TreeVertex.mapC (wembCoupon W))
  rw [List.length_map, List.map_map, List.map_map]
  rfl

/-- The step vertices of an embedded layer are the relabelled original step vertices. -/
theorem stepVertices_wembExpr_eqRec (vs : List (TreeVertex R.signature R.Perms)) (g : R.Perms)
    {l r u u' v : List (Fin R.letters)} (h : u = u') (X : Expr R.signature u v)
    (H : ∀ ℓ : Expr.Labels R.Perms R.readerCount (Expr.tensor (Expr.tensor (Expr.id l) X) (Expr.id r)),
      stepVertices (R.adjoinWire W).slotAct (vs.map (TreeVertex.mapC (wembCoupon W))) g
          (wembExpr W (Expr.tensor (Expr.tensor (Expr.id l) X) (Expr.id r)))
          (wembLabels W (Expr.tensor (Expr.tensor (Expr.id l) X) (Expr.id r)) ℓ) =
        (stepVertices R.slotAct vs g (Expr.tensor (Expr.tensor (Expr.id l) X) (Expr.id r)) ℓ).map
          (TreeVertex.mapC (wembCoupon W)))
    (ℓ : Expr.Labels R.Perms R.readerCount
      (Expr.tensor (Expr.tensor (Expr.id l) (h ▸ X : Expr R.signature u' v)) (Expr.id r))) :
    stepVertices (R.adjoinWire W).slotAct (vs.map (TreeVertex.mapC (wembCoupon W))) g
        (wembExpr W (Expr.tensor (Expr.tensor (Expr.id l) (h ▸ X : Expr R.signature u' v)) (Expr.id r)))
        (wembLabels W (Expr.tensor (Expr.tensor (Expr.id l) (h ▸ X : Expr R.signature u' v)) (Expr.id r)) ℓ) =
      (stepVertices R.slotAct vs g
          (Expr.tensor (Expr.tensor (Expr.id l) (h ▸ X : Expr R.signature u' v)) (Expr.id r)) ℓ).map
        (TreeVertex.mapC (wembCoupon W)) := by
  subst h
  exact H ℓ

/-- The tree vertices of an embedded expression are the relabelled original tree vertices. -/
theorem treeVertices_wembExpr_eqRec {u u' v : List (Fin R.letters)} (h : u = u') (e : Expr R.signature u v)
    (H : ∀ ℓ : Expr.Labels R.Perms R.readerCount e,
      treeVertices (R.adjoinWire W).slotAct (wembExpr W e) (wembLabels W e ℓ) =
        (treeVertices R.slotAct e ℓ).map (TreeVertex.mapC (wembCoupon W)))
    (ℓ' : Expr.Labels R.Perms R.readerCount (h ▸ e : Expr R.signature u' v)) :
    treeVertices (R.adjoinWire W).slotAct (wembExpr W (h ▸ e : Expr R.signature u' v))
        (wembLabels W (h ▸ e : Expr R.signature u' v) ℓ') =
      (treeVertices R.slotAct (h ▸ e : Expr R.signature u' v) ℓ').map (TreeVertex.mapC (wembCoupon W)) := by
  subst h
  exact H ℓ'

/-- The tree vertices of a composite are the step vertices over the first factor. -/
theorem treeVertices_comp_eq {n : ℕ} {S : CouponSignature n} {G : Type} {readers : Fin n → ℕ}
    (act : G → Fin n → ℕ → ℕ) {u v w : List (Fin n)} (s : Expr S u v) (B : Expr S v w)
    (ℓ : Expr.Labels G readers (Expr.comp s B)) :
    treeVertices act (Expr.comp s B) ℓ = stepVertices act (treeVertices act s ℓ.2.1) ℓ.1 B ℓ.2.2 := rfl

/-- The tree vertices of a tensor product combine those of the factors with shifted positions. -/
theorem treeVertices_tensor_eq {n : ℕ} {S : CouponSignature n} {G : Type} {readers : Fin n → ℕ}
    (act : G → Fin n → ℕ → ℕ) {u v u' v' : List (Fin n)} (s : Expr S u v) (s' : Expr S u' v')
    (ℓ : Expr.Labels G readers (Expr.tensor s s')) :
    treeVertices act (Expr.tensor s s') ℓ =
      treeVertices act s ℓ.2.1 ++ (treeVertices act s' ℓ.2.2).map fun x => x.movePositions fun q => q + v.length :=
  rfl

/-- The tree vertices of an embedded composite are the step vertices over the embedded first factor.
-/
theorem treeVertices_wembExpr_comp {u v w : List (Fin R.letters)} (s : Expr R.signature u v)
    (B : Expr R.signature v w) (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp s B)) :
    treeVertices (R.adjoinWire W).slotAct (wembExpr W (Expr.comp s B)) (wembLabels W (Expr.comp s B) ℓ) =
      stepVertices (R.adjoinWire W).slotAct
        (treeVertices (R.adjoinWire W).slotAct (wembExpr W s) (wembLabels W s ℓ.2.1)) ℓ.1 (wembExpr W B)
        (wembLabels W B ℓ.2.2) := rfl

/-- The tree vertices of an embedded tensor product combine those of the factors. -/
theorem treeVertices_wembExpr_tensor {w w' : List (Fin R.letters)} (s : Expr R.signature [] w)
    (s' : Expr R.signature [] w') (ℓ : Expr.Labels R.Perms R.readerCount (Expr.tensor s s')) :
    treeVertices (R.adjoinWire W).slotAct (wembExpr W (Expr.tensor s s')) (wembLabels W (Expr.tensor s s') ℓ) =
      treeVertices (R.adjoinWire W).slotAct (wembExpr W s) (wembLabels W s ℓ.2.1) ++
        (treeVertices (R.adjoinWire W).slotAct (wembExpr W s') (wembLabels W s' ℓ.2.2)).map
          (fun x => x.movePositions fun q => q + (w.map wemb).length) :=
  treeVertices_castExpr (R.adjoinWire W).slotAct _ _ (Expr.tensor (wembExpr W s) (wembExpr W s'))
    ((ℓ.1, wembLabels W s ℓ.2.1, wembLabels W s' ℓ.2.2) :
      Expr.Labels (R.adjoinWire W).Perms (R.adjoinWire W).readerCount (Expr.tensor (wembExpr W s) (wembExpr W s'))) _

/-- **The vertices of the image of a tree state without grows** are those of the tree state, with the coupon types
renamed. -/
theorem treeVertices_wembExpr {w : List (Fin R.letters)} {m : Expr R.signature [] w} (hm : Bend.IsFlatTreeState m) :
    ∀ ℓ : Expr.Labels R.Perms R.readerCount m,
      treeVertices (R.adjoinWire W).slotAct (wembExpr W m) (wembLabels W m ℓ) =
        (treeVertices R.slotAct m ℓ).map (TreeVertex.mapC (wembCoupon W)) := by
  induction hm with
  | state k h =>
    refine treeVertices_wembExpr_eqRec W h (Expr.coupon k) (fun ℓ => ?_)
    refine (treeVertices_castExpr (R.adjoinWire W).slotAct (input_wembCoupon W k) (output_wembCoupon W k)
      (Expr.coupon (wembCoupon W k)) ℓ _).trans ?_
    show [freshVertex (wembCoupon W k) [ℓ] 0 ((R.adjoinWire W).signature.output (wembCoupon W k)).length] =
      [(freshVertex k [ℓ] 0 (R.signature.output k).length).mapC (wembCoupon W)]
    rw [output_wembCoupon, List.length_map]
    rfl
  | @insert l r s k h _ ih =>
    intro ℓ
    rw [treeVertices_wembExpr_comp, treeVertices_comp_eq, ih ℓ.2.1]
    exact stepVertices_wembExpr_eqRec W _ ℓ.1 h (Expr.coupon k)
      (stepVertices_wembExpr_insert W _ ℓ.1 l r k h) ℓ.2.2
  | @read l r a s _ ih =>
    intro ℓ
    rw [treeVertices_wembExpr_comp, treeVertices_comp_eq, ih ℓ.2.1]
    exact stepVertices_wembExpr_read W _ ℓ.1 l r a ℓ.2.2
  | @juxtapose w w' s s' _ _ ih ih' =>
    intro ℓ
    rw [treeVertices_wembExpr_tensor, ih ℓ.2.1, ih' ℓ.2.2, treeVertices_tensor_eq, List.map_append, List.map_map,
      List.map_map, List.length_map]
    rfl

/-- **The selection at `R⁺` of the image of a tree state without grows** is the selection at `R` of the tree state,
along tables of pieces that agree on the old letters. -/
theorem treeSel_wembExpr {p : ℕ} (pieceOfP : Fin (R.letters + 2) → List ℕ → Fin p)
    (pieceOf : Fin R.letters → List ℕ → Fin p) (hpo : ∀ b rs, pieceOfP (wemb b) rs = pieceOf b rs)
    {w : List (Fin R.letters)} {m : Expr R.signature [] w} (hm : Bend.IsFlatTreeState m)
    (ℓ : Expr.Labels R.Perms R.readerCount m) :
    treeSel (R.adjoinWire W).slotAct pieceOfP (wembExpr W m) (wembLabels W m ℓ) = treeSel R.slotAct pieceOf m ℓ := by
  unfold treeSel
  simp only [treeVertices_wembExpr W hm ℓ, treeReaderAt_mapC]
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  simp [hpo]

/-- Tree selections of equal expressions agree along the label cast. -/
theorem treeSel_eq_of_eq {n p : ℕ} {S : CouponSignature n} {G : Type} {readers : Fin n → ℕ}
    (act : G → Fin n → ℕ → ℕ) (pieceOf : Fin n → List ℕ → Fin p) {w : List (Fin n)} {m m' : Expr S [] w}
    (h : m = m') (ℓ : Expr.Labels G readers m) :
    treeSel act pieceOf m ℓ = treeSel act pieceOf m' (cast (congrArg (Expr.Labels G readers) h) ℓ) := by
  subst h
  rfl

/-- **The selection of the readers at `R⁺` on the domain is `wembSel`** (Lemma 15.17): on the read tree state of an
input of the domain, the pieces selected at `R⁺` along a table agreeing with that of `R` on the old letters are those
selected at `R` on its preimage. -/
theorem treeSel_eq_wembSel {laws : R.Laws} {P : Fin R.signature.coupons → Prop} {p : ℕ}
    (pieceOfP : Fin (R.letters + 2) → List ℕ → Fin p) (pieceOf : Fin R.letters → List ℕ → Fin p)
    (hpo : ∀ b rs, pieceOfP (wemb b) rs = pieceOf b rs) {w : List (Fin (R.letters + 2))}
    {t : Expr (R.adjoinWire W).signature [] w} {c : Expr (R.adjoinWire W).signature w []} (h : WembDom W laws P t c)
    (ℓ : Expr.Labels (R.adjoinWire W).Perms (R.adjoinWire W).readerCount (Bend.readAll t)) :
    treeSel (R.adjoinWire W).slotAct pieceOfP (Bend.readAll t) ℓ = wembSel W pieceOf (Bend.readAll t) ℓ := by
  obtain ⟨w₀, t₀, c₀, hw, rfl, -, ht₀, -⟩ := h
  subst hw
  have hm : Bend.readAll (castExpr rfl rfl (wembExpr W t₀)) = wembExpr W (Bend.readAll t₀) :=
    (wembExpr_readAll W t₀).symm
  have hx : WembPre W (Bend.readAll (castExpr rfl rfl (wembExpr W t₀))) ⟨w₀, Bend.readAll t₀⟩ := ⟨rfl, hm.symm⟩
  rw [wembSel_eq W pieceOf _ ℓ hx, treeSel_eq_of_eq _ _ hm ℓ,
    ← treeSel_wembExpr W pieceOfP pieceOf hpo (Bend.readAll_flat ht₀), Equiv.apply_symm_apply]

/-- The tables of pieces of `R⁺` and of `R` agreeing on the old letters give the same selection of pieces there. -/
theorem pieceOfTable_wemb {p : ℕ}
    (pieceAtP : (b : Fin (R.letters + 2)) → Option (Fin ((R.adjoinWire W).readerCount b)) → Fin p)
    (pieceAt : (b : Fin R.letters) → Option (Fin (R.readerCount b)) → Fin p)
    (h : ∀ b o, pieceAtP (wemb b) o = pieceAt b o) (b : Fin R.letters) (rs : List ℕ) :
    (R.adjoinWire W).pieceOfTable pieceAtP (wemb b) rs = R.pieceOfTable pieceAt b rs :=
  h b _

/-- **The word bridge** (Lemma 15.17): on the domain, the pieces selected by the readers at `R⁺` along a table of
pieces agreeing with a table of `R` on the old letters are `wembSel`. -/
theorem treeSel_pieceOfTable_eq_wembSel {laws : R.Laws} {P : Fin R.signature.coupons → Prop} {p : ℕ}
    (pieceAtP : (b : Fin (R.letters + 2)) → Option (Fin ((R.adjoinWire W).readerCount b)) → Fin p)
    (pieceAt : (b : Fin R.letters) → Option (Fin (R.readerCount b)) → Fin p)
    (h : ∀ b o, pieceAtP (wemb b) o = pieceAt b o) {w : List (Fin (R.letters + 2))}
    {t : Expr (R.adjoinWire W).signature [] w} {c : Expr (R.adjoinWire W).signature w []} (hd : WembDom W laws P t c)
    (ℓ : Expr.Labels (R.adjoinWire W).Perms (R.adjoinWire W).readerCount (Bend.readAll t)) :
    treeSel (R.adjoinWire W).slotAct ((R.adjoinWire W).pieceOfTable pieceAtP) (Bend.readAll t) ℓ =
      wembSel W (R.pieceOfTable pieceAt) (Bend.readAll t) ℓ :=
  treeSel_eq_wembSel W _ _ (pieceOfTable_wemb W pieceAtP pieceAt h) hd ℓ

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
