module

public import SymPlGH.Even.Direct.Route.RouteCatalogue
public import SymPlGH.Even.Direct.CatalogueReps
public import SymPlGH.Even.Direct.Even.EvenRouteNames

/-!
# The even record datum of the route from the catalogue

Lemmas 14.24 and 14.32 (the carriers and readers of the names), Lemma 14.34
(Lemma 14.34: the coupons of the expression), Theorem 14.1.

The datum of the route is built from the carriers of its names (`EvenDatumCore.ofNames`) with the coupons of the
route catalogue (`routeDatum`); its coupons are the keys of the catalogue, so the hypotheses `hc`, `hW`, `hT` of
`occOf_rep` hold by definition.

The keys of the families indexed by all letters (the letter transports, the passages of the rails) are those of
the **canonical letters**: a letter of a name is its own canonical letter, any other letter has the first name
(`canonLetter`). A letter and its canonical letter have the same datum letter (`lo_canonLetter`), so the coupon of
the canonical key has the datum words of every letter with that datum letter (`transIdx_input`, `transIdx_output`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## Canonical letters -/

/-- The canonical name: a name itself, the first name otherwise. -/
def canonName (names : List ℕ) (n : ℕ) : ℕ := if n ∈ names then n else names.headD 0

/-- The canonical letter: the canonical name in the same orientation. -/
def canonLetter (names : List ℕ) (x : Letter) : Letter := (canonName names x.1, x.2)

/-- The canonical name of a nonempty name list is a listed name. -/
theorem canonName_mem {names : List ℕ} (h : 0 < names.length) (n : ℕ) : canonName names n ∈ names := by
  unfold canonName
  split_ifs with hn
  · exact hn
  · cases names with
    | nil => simp at h
    | cons a l => exact List.mem_cons_self

/-- The canonical name of a listed name is itself. -/
theorem canonName_of_mem {names : List ℕ} {n : ℕ} (h : n ∈ names) : canonName names n = n := by
  simp [canonName, h]

/-- Taking the canonical name is idempotent. -/
theorem canonName_idem {names : List ℕ} (h : 0 < names.length) (n : ℕ) :
    canonName names (canonName names n) = canonName names n :=
  canonName_of_mem (canonName_mem h n)

/-- Taking the canonical letter is idempotent. -/
theorem canonLetter_idem {names : List ℕ} (h : 0 < names.length) (x : Letter) :
    canonLetter names (canonLetter names x) = canonLetter names x := by
  simp [canonLetter, canonName_idem h]

namespace EvenDatumCore

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e names dimOf)

/-- The index of the canonical name is the index of the name. -/
theorem nameIdx_canonName (n : ℕ) : C.nameIdx (canonName names n) = C.nameIdx n := by
  unfold canonName
  split_ifs with hn
  · rfl
  · have hl : ¬ names.idxOf n < names.length := fun h => hn (List.idxOf_lt_length_iff.mp h)
    obtain ⟨a, l, rfl⟩ : ∃ a l, names = a :: l := by
      cases names with
      | nil => exact absurd C.names_pos (by simp)
      | cons a l => exact ⟨a, l, rfl⟩
    apply Fin.ext
    simp only [nameIdx, hl, dite_false, List.headD_cons, List.idxOf_cons_self]
    split <;> rfl

/-- The datum letter of the canonical letter is the datum letter. -/
theorem lo_canonLetter (x : Letter) : C.lo (canonLetter names x) = C.lo x := by
  simp only [lo, canonLetter, nameIdx_canonName]

end EvenDatumCore

/-! ## The datum -/

variable {L : ExactFieldPresentation} [StarRing L.K] {T : ReplayTable L.K} (κ : RouteKeyData (K := L.K))
  {dimOf : ℕ → ℕ}

/-- **The even record datum of the route** (for Lemma 14.32): the carriers, mates, sorts and readers of
the names, and the coupons of the route catalogue. -/
def routeDatum (names_pos : 0 < κ.names.length) {σ : Type} [Fintype σ] [DecidableEq σ]
    (F : CodeFamily σ) {n : ℕ} (sort : Fin (n + 2) → σ) {k : ℕ} (R : F.SlotResolution sort k)
    (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s))
    (cross_algebraic : ∀ s t x y, IsAlgebraic ℚ (F.cross s t x y))
    (ι_algebraic : ∀ x i, IsAlgebraic ℚ (R.ι x i))
    (N : ∀ i : Fin κ.names.length, NameCarriers F (dimOf κ.names[i]))
    (carrier_algebraic : ∀ i o s u v, IsAlgebraic ℚ (((N i).carrier o).pass s u v))
    (reader_algebraic : ∀ i o x u v, IsAlgebraic ℚ (((N i).reader o).proj x u v))
    (table_algebraic : ∀ x : L.K, IsAlgebraic ℚ (L.complexEmbedding x)) (A : RangeActuals R) :
    EvenDatumCore L.K L.complexEmbedding κ.names dimOf :=
  EvenDatumCore.ofNames names_pos F sort R full cross_algebraic ι_algebraic N carrier_algebraic reader_algebraic
    (routeCatalogue κ (T := T)).coupons (routeCatalogue κ (T := T)).couponWords
    (routeCatalogue κ (T := T)).couponTable table_algebraic A

/-- The data of a datum whose coupons are those of the route catalogue. -/
structure RouteCoupons (C : EvenDatumCore L.K L.complexEmbedding κ.names dimOf) : Prop where
  coupons : (routeCatalogue κ (T := T)).coupons = C.coupons
  words : ∀ k, C.couponWords (Fin.cast coupons k) = (routeCatalogue κ (T := T)).couponWords k
  table : ∀ k, C.couponTable (Fin.cast coupons k) = (routeCatalogue κ (T := T)).couponTable k

/-- The route datum carries the route coupons. -/
theorem routeCoupons_routeDatum (names_pos : 0 < κ.names.length) {σ : Type} [Fintype σ] [DecidableEq σ]
    (F : CodeFamily σ) {n : ℕ} (sort : Fin (n + 2) → σ) {k : ℕ} (R : F.SlotResolution sort k)
    (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s))
    (cross_algebraic : ∀ s t x y, IsAlgebraic ℚ (F.cross s t x y))
    (ι_algebraic : ∀ x i, IsAlgebraic ℚ (R.ι x i))
    (N : ∀ i : Fin κ.names.length, NameCarriers F (dimOf κ.names[i]))
    (carrier_algebraic : ∀ i o s u v, IsAlgebraic ℚ (((N i).carrier o).pass s u v))
    (reader_algebraic : ∀ i o x u v, IsAlgebraic ℚ (((N i).reader o).proj x u v))
    (table_algebraic : ∀ x : L.K, IsAlgebraic ℚ (L.complexEmbedding x)) (A : RangeActuals R) :
    RouteCoupons κ (T := T) (routeDatum κ (T := T) names_pos F sort R full cross_algebraic ι_algebraic N
      carrier_algebraic reader_algebraic table_algebraic A) where
  coupons := rfl
  words _ := rfl
  table _ := rfl

namespace RouteCoupons

variable {κ} {C : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} (H : RouteCoupons κ (T := T) C)
  {f : ℂ → L.K} {conj : L.K →+* L.K}

/-- The datum coupon of a key of the catalogue. -/
def idx (key : CouponKey) (h : key ∈ κ.keys (T := T)) : Fin C.coupons :=
  Fin.cast H.coupons ((routeCatalogue κ (T := T)).index key h)

/-- The words of the coupon at the index of a key are the key words. -/
theorem idx_words (key : CouponKey) (h : key ∈ κ.keys (T := T)) :
    C.couponWords (H.idx key h) = κ.words (T := T) key :=
  (H.words _).trans ((routeCatalogue κ (T := T)).couponWords_index key h)

/-- The table of the coupon at the index of a key is the key table. -/
theorem idx_table (key : CouponKey) (h : key ∈ κ.keys (T := T)) :
    C.couponTable (H.idx key h) = κ.table (T := T) key :=
  (H.table _).trans ((routeCatalogue κ (T := T)).couponTable_index key h)

/-- The inputs of the coupon at the index of a key are its input letters. -/
theorem idx_input (key : CouponKey) (h : key ∈ κ.keys (T := T)) :
    (C.datum f conj).signature.input (C.tableCoupon f conj (H.idx key h)) = (κ.words (T := T) key).1.map C.lo := by
  rw [C.tableCoupon_input, H.idx_words]

/-- The outputs of the coupon at the index of a key are its output letters. -/
theorem idx_output (key : CouponKey) (h : key ∈ κ.keys (T := T)) :
    (C.datum f conj).signature.output (C.tableCoupon f conj (H.idx key h)) = (κ.words (T := T) key).2.map C.lo := by
  rw [C.tableCoupon_output, H.idx_words]

/-- **A coupon of the catalogue represents its entries** (Lemma 14.34). -/
theorem mapRep_idx (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z) (key : CouponKey)
    (h : key ∈ κ.keys (T := T)) :
    MapRep (C.datum f conj).letterDim (C.datum f conj).signatureMat
      (SymPlGH.Evaluation.Odd.Record.Expr.coupon (C.tableCoupon f conj (H.idx key h))) (κ.table (T := T) key) :=
  (C.mapRep_tableCoupon (conj := conj) (RingHom.id L.K) (fun _ => rfl) hf (H.idx key h)).congr fun y x => by
    rw [RingHom.id_apply, H.idx_table]

end RouteCoupons

end SymPlGH.Record.Direct
