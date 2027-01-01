module

public import SymPlGH.Paper.Section14RecordPlusEvalTable
public import SymPlGH.Paper.Section14RecordPlusEntryIslandValues
public import SymPlGH.Evaluation.Odd.Record.BendingDatumMatrices

/-!
# The values of the expressions of the route in `D⁺` (Section 14.10)

The datum of `D⁺` is the datum of the route with further coupons. A coupon of the plane expressions of the route is a
coupon of those of `D⁺` with the same matrix (`EvenDatumCore'.signatureMat_oldSig_heq`): a coupon of the route has its
words and entries, a genuine cup or cap of a letter is the genuine cup or cap of the letter. Along a map of coupon types
keeping the matrices, an expression keeps its value (`value_mapSig_of_heq`), so an expression of the route read as an
expression of `D⁺` has its value (`EvenDatumCore'.value_oldExpr`, `expValue_plusOldExpr`), and an island table of `D⁺`
from a table of the route has the values of the route (`expValue_plusIslandOf`). The lifted letters of the typed datum
of `D⁺` read the dimensions of `D⁺` and the matrices of its untyped signature are those of `D⁺`
(`routeLifted_plusTD_dim`, `routeMat_plusCore`, `expValue_routeMat_iff`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
open scoped Kronecker

section Generic

variable {n : ℕ} {S S' : CouponSignature n} (dim : Fin n → ℕ) {𝕜 : Type} [CommRing 𝕜]

theorem value_cast_of_heq {a b u v : List (Fin n)} (ha : a = u) (hb : b = v)
    (mat' : ∀ k, Matrix (WordIdx dim (S'.output k)) (WordIdx dim (S'.input k)) 𝕜)
    {M : Matrix (WordIdx dim b) (WordIdx dim a) 𝕜} {N : Matrix (WordIdx dim v) (WordIdx dim u) 𝕜} (h : HEq M N)
    (e' : Expr S' a b) (he' : Expr.value dim mat' e' = M) : Expr.value dim mat' (hb ▸ ha ▸ e' : Expr S' u v) = N := by
  subst ha hb
  exact he'.trans (eq_of_heq h)

/-- **The value of an expression along a map of coupon types** is its value, when the matrix of every image coupon is
that of the coupon. -/
theorem value_mapSig_of_heq (f : Fin S.coupons → Fin S'.coupons) (hin : ∀ k, S'.input (f k) = S.input k)
    (hout : ∀ k, S'.output (f k) = S.output k)
    (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) 𝕜)
    (mat' : ∀ k, Matrix (WordIdx dim (S'.output k)) (WordIdx dim (S'.input k)) 𝕜)
    (hmat : ∀ k, HEq (mat' (f k)) (mat k)) :
    ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.value dim mat' (Expr.mapSig f hin hout e) = Expr.value dim mat e
  | _, _, .coupon k => value_cast_of_heq dim (hin k) (hout k) mat' (hmat k) (.coupon (f k)) rfl
  | _, _, .id _ => rfl
  | _, _, .read _ => rfl
  | _, _, .comp e e' => by
      show Expr.value dim mat' (Expr.mapSig f hin hout e') * Expr.value dim mat' (Expr.mapSig f hin hout e) = _
      rw [value_mapSig_of_heq f hin hout mat mat' hmat e, value_mapSig_of_heq f hin hout mat mat' hmat e']
      rfl
  | _, _, .tensor e e' => by
      show (Expr.value dim mat' (Expr.mapSig f hin hout e) ⊗ₖ Expr.value dim mat' (Expr.mapSig f hin hout e')).submatrix
        _ _ = _
      rw [value_mapSig_of_heq f hin hout mat mat' hmat e, value_mapSig_of_heq f hin hout mat mat' hmat e']
      rfl

theorem expValue_castSource {u u' v : List (Fin n)} (h : u = u')
    (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) 𝕜) (e : OExpr S u v)
    (F : List ℕ → List ℕ → 𝕜) : ExpValue dim mat (castSource h e) F ↔ ExpValue dim mat e F :=
  mapRep_castSource h e F

theorem expValue_castTarget {u v v' : List (Fin n)} (h : v = v')
    (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) 𝕜) (e : OExpr S u v)
    (F : List ℕ → List ℕ → 𝕜) : ExpValue dim mat (castTarget h e) F ↔ ExpValue dim mat e F :=
  mapRep_castTarget h e F

end Generic

namespace EvenDatumCore'

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e names dimOf) (ks : List PlusKey) (words : PlusKey → Word × Word)
  (table : PlusKey → List ℕ → List ℕ → K') {L : PlanarCounting.Statement.ExactFieldPresentation}
  (f : ℂ → L.K) (conj : L.K →+* L.K)

theorem withKeys_coupon_heq (k : Fin C.coupons) :
    HEq (((withKeys C ks words table).datum f conj).coupon (oldIdx C ks words table k)) ((C.datum f conj).coupon k) := by
  have key : ∀ (w w' : Word × Word), w = w' → ∀ (t t' : List ℕ → List ℕ → K'), t = t' →
      HEq (fun (o : WordIdx (C.datum f conj).letterDim (w.2.map C.lo))
          (i : WordIdx (C.datum f conj).letterDim (w.1.map C.lo)) =>
            f (e (t (idxList (C.datum f conj).letterDim _ o) (idxList (C.datum f conj).letterDim _ i))))
        (fun (o : WordIdx (C.datum f conj).letterDim (w'.2.map C.lo))
          (i : WordIdx (C.datum f conj).letterDim (w'.1.map C.lo)) =>
            f (e (t' (idxList (C.datum f conj).letterDim _ o) (idxList (C.datum f conj).letterDim _ i)))) := by
    intro w w' hw t t' ht
    subst hw ht
    rfl
  exact key _ _ (oldIdx_words C ks words table k) _ _ (oldIdx_table C ks words table k)

/-- **The matrix of the coupon of `D⁺` of a coupon of the plane expressions of a datum is its matrix.** -/
theorem signatureMat_oldSig_heq (k : Fin (C.datum f conj).signature.coupons) :
    HEq (((withKeys C ks words table).datum f conj).signatureMat (oldSig C ks words table f conj k))
      ((C.datum f conj).signatureMat k) := by
  have hc : (C.datum f conj).coupons = C.coupons := rfl
  have hc' : ((withKeys C ks words table).datum f conj).coupons = C.coupons + ks.length := rfl
  have hl : (C.datum f conj).letters = 2 * names.length := rfl
  have hl' : ((withKeys C ks words table).datum f conj).letters = 2 * names.length := rfl
  have hk : k.val < C.coupons + 2 * names.length + 2 * names.length := k.2
  by_cases h : k.val < C.coupons
  · have ho : (oldSig C ks words table f conj k).val = k.val := by
      unfold oldSig; rw [dif_pos h]
    have h' : (oldSig C ks words table f conj k).val < ((withKeys C ks words table).datum f conj).coupons := by
      rw [ho]; show k.val < C.coupons + ks.length; omega
    refine (RecordDatum.signatureMat_heq_coupon _ _ h').trans (HEq.trans ?_
      (RecordDatum.signatureMat_heq_coupon _ k h).symm)
    have e1 : (⟨(oldSig C ks words table f conj k).val, h'⟩ : Fin ((withKeys C ks words table).datum f conj).coupons)
        = (show Fin ((withKeys C ks words table).datum f conj).coupons from oldIdx C ks words table ⟨k.val, h⟩) :=
      Fin.ext ho
    rw [e1]
    exact withKeys_coupon_heq C ks words table f conj ⟨k.val, h⟩
  · have ho : (oldSig C ks words table f conj k).val = k.val + ks.length := by
      unfold oldSig; rw [dif_neg h]
    have n1 : ¬ (oldSig C ks words table f conj k).val < ((withKeys C ks words table).datum f conj).coupons := by
      rw [ho]; show ¬ k.val + ks.length < C.coupons + ks.length; omega
    by_cases h₂ : k.val < C.coupons + 2 * names.length
    · have n2 : (oldSig C ks words table f conj k).val <
          ((withKeys C ks words table).datum f conj).coupons + ((withKeys C ks words table).datum f conj).letters := by
        rw [ho]; show k.val + ks.length < C.coupons + ks.length + 2 * names.length; omega
      refine (RecordDatum.signatureMat_heq_cup _ _ n1 n2).trans (HEq.trans ?_
        (RecordDatum.signatureMat_heq_cup _ k h h₂).symm)
      have ea : (⟨(oldSig C ks words table f conj k).val - ((withKeys C ks words table).datum f conj).coupons,
          by omega⟩ : Fin ((withKeys C ks words table).datum f conj).letters) =
          ⟨k.val - (C.datum f conj).coupons, by omega⟩ := by
        apply Fin.ext; show (oldSig C ks words table f conj k).val - (C.coupons + ks.length) = k.val - C.coupons
        omega
      rw [ea]
      rfl
    · have n2 : ¬ (oldSig C ks words table f conj k).val <
          ((withKeys C ks words table).datum f conj).coupons + ((withKeys C ks words table).datum f conj).letters := by
        rw [ho]; show ¬ k.val + ks.length < C.coupons + ks.length + 2 * names.length; omega
      refine (RecordDatum.signatureMat_heq_cap _ _ n1 n2).trans (HEq.trans ?_
        (RecordDatum.signatureMat_heq_cap _ k h h₂).symm)
      have ea : (⟨(oldSig C ks words table f conj k).val - ((withKeys C ks words table).datum f conj).coupons -
          ((withKeys C ks words table).datum f conj).letters, by
            have := (oldSig C ks words table f conj k).2; simp only [RecordDatum.signature] at this; omega⟩ :
            Fin ((withKeys C ks words table).datum f conj).letters) =
          ⟨k.val - (C.datum f conj).coupons - (C.datum f conj).letters, by omega⟩ := by
        apply Fin.ext
        show (oldSig C ks words table f conj k).val - (C.coupons + ks.length) - 2 * names.length =
          k.val - C.coupons - 2 * names.length
        omega
      rw [ea]
      rfl

/-- **The value of an expression of a datum as an expression of the datum with further coupons** is its value. -/
theorem value_oldExpr {u v : List (Fin (2 * names.length))} (x : OExpr (C.datum f conj).signature u v) :
    Expr.value ((withKeys C ks words table).datum f conj).letterDim
        ((withKeys C ks words table).datum f conj).signatureMat (oldExpr C ks words table f conj x) =
      Expr.value (C.datum f conj).letterDim (C.datum f conj).signatureMat x :=
  value_mapSig_of_heq (C.datum f conj).letterDim _ _ _ _ _ (signatureMat_oldSig_heq C ks words table f conj) x

theorem expValue_oldExpr_iff {u v : List (Fin (2 * names.length))} (x : OExpr (C.datum f conj).signature u v)
    (F : List ℕ → List ℕ → L.K) :
    ExpValue ((withKeys C ks words table).datum f conj).letterDim
        ((withKeys C ks words table).datum f conj).signatureMat (oldExpr C ks words table f conj x) F ↔
      MapRep (C.datum f conj).letterDim (C.datum f conj).signatureMat x F := by
  unfold ExpValue MapRep
  rw [value_oldExpr]
  exact Iff.rfl

end EvenDatumCore'

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey)

set_option hygiene false in
local notation "𝐟" => rangeSection (routeLetters X).K
set_option hygiene false in
local notation "𝐜" => starRingEnd (routeLetters X).K.K

/-- The lifted letters of the typed datum of `D⁺` read the dimensions of the record datum of `D⁺`. -/
theorem routeLifted_plusTD_dim :
    (routeLifted (plusTD X R ex) 𝐟 𝐜 (routePerm X)).dim = (plusRD X R ex).letterDim := rfl

theorem routeMat_plusCore : routeMat (plusCore X R ex) 𝐟 𝐜 = (plusRD X R ex).signatureMat := rfl

theorem expValue_plusOldExpr {u v : List (Fin (2 * (routeKeyData X R).names.length))}
    (x : OExpr ((routeDatumAt X R).datum 𝐟 𝐜).signature u v) (F : List ℕ → List ℕ → (routeLetters X).K.K) :
    ExpValue (plusRD X R ex).letterDim (plusRD X R ex).signatureMat (plusOldExpr X R ex x) F ↔
      MapRep ((routeDatumAt X R).datum 𝐟 𝐜).letterDim ((routeDatumAt X R).datum 𝐟 𝐜).signatureMat x F :=
  EvenDatumCore'.expValue_oldExpr_iff (routeDatumAt X R) (plusKeysAt X R ex)
    (plusWords (routeTable X R) (routeKeyData X R)) (plusTable (routeTable X R) (routeKeyData X R)) 𝐟 𝐜 x F

theorem expValue_routeMat_iff {u v : List (Fin (plusRD X R ex).letters)}
    (E : OExpr (plusRD X R ex).signature u v) (F : List ℕ → List ℕ → (routeLetters X).K.K) :
    ExpValue (routeLifted (plusTD X R ex) 𝐟 𝐜 (routePerm X)).dim (routeMat (plusCore X R ex) 𝐟 𝐜) E F ↔
      ExpValue (plusRD X R ex).letterDim (plusRD X R ex).signatureMat E F := Iff.rfl

attribute [local irreducible] routeDatumAt plusCore in
/-- **An island table of `D⁺` from a table of the route has the values of the route**: where the table of the route has
an entry of value `F`, the island table has an entry of value `F`. -/
theorem expValue_plusIslandOf
    {rt : ℕ → (u v : Word) → Option (OExpr ((routeDatumAt X R).datum 𝐟 𝐜).signature (u.map (routeDatumAt X R).lo)
      (v.map (routeDatumAt X R).lo))} {l : ℕ} {u v : Word}
    {x : OExpr ((routeDatumAt X R).datum 𝐟 𝐜).signature (u.map (routeDatumAt X R).lo) (v.map (routeDatumAt X R).lo)}
    (hx : rt l u v = some x) {F : List ℕ → List ℕ → (routeLetters X).K.K}
    (hF : MapRep ((routeDatumAt X R).datum 𝐟 𝐜).letterDim ((routeDatumAt X R).datum 𝐟 𝐜).signatureMat x F) :
    ∃ E, plusIslandOf X R ex rt l u v = some E ∧
      ExpValue (routeLifted (plusTD X R ex) 𝐟 𝐜 (routePerm X)).dim (routeMat (plusCore X R ex) 𝐟 𝐜) E F := by
  refine ⟨castSource (congrArg (List.map · u) (routeLo_eq_plusLo X R ex))
    (castTarget (congrArg (List.map · v) (routeLo_eq_plusLo X R ex)) (plusOldExpr X R ex x)), ?_, ?_⟩
  · unfold plusIslandOf
    exact congrArg (Option.map _) hx
  · rw [expValue_routeMat_iff, expValue_castSource, expValue_castTarget]
    exact (expValue_plusOldExpr X R ex x F).mpr hF

end Route

end SymPlGH.Paper.Section14Record
