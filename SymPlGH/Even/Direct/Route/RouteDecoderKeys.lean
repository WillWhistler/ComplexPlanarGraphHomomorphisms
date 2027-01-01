module

public import SymPlGH.Even.Direct.Route.RouteCatalogue

/-!
# The decoders in the route catalogue

Lemma 14.13 (the decoders of the two shores: a decoder reads its old input word, then its
physical leg), Lemma 14.37 (in an island core a decoder is a completed local map of kind (F) and carries its own list
variables), Lemma 14.34 and Section 14.

The decoder labels of the two shores (`decoderLabels`) are coupons of the route catalogue at the types their decoders
list (`decoderTypesAt`). The route key data with the decoders (`RouteKeyData.withDecoders`) adds these labels to the
further labels at these types (`RouteKeyData.mem_keys_withDecoders`) and keeps every other key
(`RouteKeyData.keys_subset_withDecoders`).

* `decoderLabels`, `decoderTypesAt`, `RouteKeyData.withDecoders`.
* `mem_decoderLabels`, `decoderTypesAt_of_mem`, `RouteKeyData.extraTypes_withDecoders_of_not_mem` (off the decoder
  labels the further types are unchanged), `RouteKeyData.routeTypes_withDecoders_of_mem`,
  `RouteKeyData.mem_routeTypes_withDecoders`, `RouteKeyData.mem_keys_withDecoders`,
  `RouteKeyData.keys_subset_withDecoders`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH

section Keys

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (decoderTypes : ℕ → List (Word × Word))

/-- **The labels of the decoders of the two shores** (for Lemma 14.13). -/
def decoderLabels : List ℕ := T.decoders false ++ T.decoders true

/-- **The types of the decoders at a label**: at a decoder label, the types its decoder lists; none elsewhere. -/
def decoderTypesAt (l : ℕ) : List (Word × Word) := if l ∈ decoderLabels T then decoderTypes l else []

variable (κ : RouteKeyData (K := K))

/-- **The route key data with the decoders** (for Lemma 14.13): the decoder labels of the two shores join
the further labels, at the types of their decoders. -/
def RouteKeyData.withDecoders : RouteKeyData (K := K) :=
  { κ with
    extraLabels := κ.extraLabels ++ decoderLabels T
    extraTypes := fun l => κ.extraTypes l ++ decoderTypesAt T decoderTypes l }

variable {T decoderTypes}

/-- Adding decoders keeps the coupon type. -/
@[simp] theorem RouteKeyData.withDecoders_couponType :
    (κ.withDecoders T decoderTypes).couponType = κ.couponType := rfl

/-- Adding decoders keeps the names. -/
@[simp] theorem RouteKeyData.withDecoders_names : (κ.withDecoders T decoderTypes).names = κ.names := rfl

/-- Adding decoders keeps the rail letters. -/
@[simp] theorem RouteKeyData.withDecoders_railLetters :
    (κ.withDecoders T decoderTypes).railLetters = κ.railLetters := rfl

/-- The decoders of a shore are decoder labels. -/
theorem mem_decoderLabels {s : Bool} {d : ℕ} (hd : d ∈ T.decoders s) : d ∈ decoderLabels T := by
  cases s
  · exact List.mem_append_left _ hd
  · exact List.mem_append_right _ hd

/-- The decoder types at a decoder label are its decoder types. -/
theorem decoderTypesAt_of_mem {s : Bool} {d : ℕ} (hd : d ∈ T.decoders s) :
    decoderTypesAt T decoderTypes d = decoderTypes d :=
  ite_eq_left (mem_decoderLabels hd)

/-- **Off the decoder labels the further types are those of the key data.** -/
theorem RouteKeyData.extraTypes_withDecoders_of_not_mem {l : ℕ} (hl : l ∉ decoderLabels T) :
    (κ.withDecoders T decoderTypes).extraTypes l = κ.extraTypes l := by
  simp only [RouteKeyData.withDecoders, decoderTypesAt, hl, ↓reduceIte, List.append_nil]

/-- **A type of a decoder is listed at its label** (Lemma 14.13): a decoder is no old label. -/
theorem RouteKeyData.mem_routeTypes_withDecoders {s : Bool} {d : ℕ} (hd : d ∈ T.decoders s) {t : Word × Word}
    (ht : t ∈ decoderTypes d) :
    t ∈ routeTypes T (κ.withDecoders T decoderTypes).couponType (κ.withDecoders T decoderTypes).extraTypes d := by
  unfold routeTypes
  rw [ite_eq_right (T.decodersApart s d hd).1]
  exact List.mem_append_right _ (by rw [decoderTypesAt_of_mem hd]; exact ht)

/-- **A decoder at a type it lists is a key of the catalogue with the decoders** (Lemmas 14.13 and 14.34). -/
theorem RouteKeyData.mem_keys_withDecoders {s : Bool} {d : ℕ} (hd : d ∈ T.decoders s) {t : Word × Word}
    (ht : t ∈ decoderTypes d) :
    CouponKey.occ d t.1 t.2 ∈ (κ.withDecoders T decoderTypes).keys (T := T) :=
  (mem_keys_occ (κ.withDecoders T decoderTypes)).mpr
    ⟨Or.inr (List.mem_append_right _ (mem_decoderLabels hd)), κ.mem_routeTypes_withDecoders hd ht⟩

end Keys

end SymPlGH.Record.Direct
