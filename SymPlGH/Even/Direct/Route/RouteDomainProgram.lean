module

public import SymPlGH.Even.Direct.RouteEntry.RouteEntryDomain
public import SymPlGH.Even.Direct.Route.RouteTextKinds
public import SymPlGH.Even.Direct.LabelledTextLiftsProgram
public import SymPlGH.Complexity.Structured.FramedListZipDefault
public import SymPlGH.Complexity.Structured.FramedListAllBool
public import SymPlGH.Complexity.Structured.FramedListLength

/-!
# The domain of the entry as a program

For Lemmas 14.36 and 14.37: membership in `Z_*` is checked, and outside it the entry is zero. The
domain of the entry at the lifts (`RouteDom`) asks one label per variable of the text, every label
decoding at the kind of its variable, and the label of every occurrence natural at its right lift the code of the
identity. It is tested in polynomial time from the tokens of the compressed expression, its word program and the
tuple of labels:

* `CExpr.varCoupons`, `tokCoupons`: the coupons of the occurrence variables, read token by token
  (`flatMap_tokCoupons`, `varCouponsProgram_tokens`);
* `occLifts_eq_offsets`: the right lift of every occurrence is the offset of its variable (`CExpr.liftOffsets`) times
  the right lift of the expression, the output permutation of a compressed expression being that of its output
  letters (`outPerm_expandVars`);
* `liftOffsetsProgram`, `occsProgram`: the offsets of the variables by the stack reading of the tokens, and the
  occurrences with their right lifts (`liftOffsetsProgram_run`, `occsProgram_run`);
* `routeDom_iff_entries`: the domain is the test of every variable (`domEntryTest`) on the list of the kinds, the
  occurrences and the labels of the variables;
* `domainProgram`: the test as a program (`domainProgram_run`);
* `labelledDomainProgram`: for the route, the test at the state of a context and the tuple it lists
  (`labelledDomainProgram_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct.CompileProg (NB BB PB)
open PlanarCounting.Statement (ExactFieldPresentation)

variable {n : ℕ} {S : CouponSignature n}

/-! ## The coupons of the variables -/

namespace CExpr

/-- **The coupons of the variables**: the coupon of an occurrence variable, nothing at a start variable, in the order
of the variables (`CExpr.varKinds`). -/
def varCoupons : CExpr S → List (Option (Fin S.coupons))
  | occ k => [some k]
  | read _ => [none]
  | table _ _ _ => []
  | identity _ => []
  | cup _ => []
  | cap _ => []
  | select ls => ls.map fun _ => none
  | comp f g => varCoupons f ++ varCoupons g
  | tensor f g => varCoupons f ++ varCoupons g

/-- There is one variable coupon per variable kind. -/
theorem length_varCoupons : ∀ c : CExpr S, (varCoupons c).length = (varKinds c).length
  | occ _ => rfl
  | read _ => rfl
  | table _ _ _ => rfl
  | identity _ => rfl
  | cup _ => rfl
  | cap _ => rfl
  | select ls => by simp [varCoupons, varKinds]
  | comp f g => by simp only [varCoupons, varKinds, List.length_append, length_varCoupons f, length_varCoupons g]
  | tensor f g => by simp only [varCoupons, varKinds, List.length_append, length_varCoupons f, length_varCoupons g]

end CExpr

/-- The coupon of a token number, when it is a coupon. -/
def tokenCoupon (S : CouponSignature n) (a : ℕ) : Option (Fin S.coupons) :=
  if h : a < S.coupons then some ⟨a, h⟩ else none

/-- **The coupons of the variables of a token**: the coupon of an occurrence (tag `0`), nothing at a reader (tag `1`)
and at a letter of a selection (tag `7`). -/
def tokCoupons (S : CouponSignature n) (t : CToken) : List (Option (Fin S.coupons)) :=
  if t.1 = 0 then [tokenCoupon S t.2.1] else if t.1 = 1 ∨ t.1 = 7 then [none] else []

/-- **The coupons of the variables are read token by token.** -/
theorem flatMap_tokCoupons : ∀ c : CExpr S, c.tokens.flatMap (tokCoupons S) = CExpr.varCoupons c
  | .occ k => by simp [CExpr.tokens, tokCoupons, tokenCoupon, CExpr.varCoupons, k.isLt]
  | .read a => by simp [CExpr.tokens, tokCoupons, CExpr.varCoupons]
  | .table l s t => by simp [CExpr.tokens, tokCoupons, CExpr.varCoupons]
  | .identity w => by simp [CExpr.tokens, tokCoupons, CExpr.varCoupons]
  | .cup w => by simp [CExpr.tokens, tokCoupons, CExpr.varCoupons]
  | .cap w => by simp [CExpr.tokens, tokCoupons, CExpr.varCoupons]
  | .select ls => by
      simp only [CExpr.tokens, List.flatMap_cons, CExpr.varCoupons]
      have h6 : tokCoupons S (6, 0, (0, false), (0, false)) = [] := by simp [tokCoupons]
      rw [h6, List.nil_append]
      induction ls with
      | nil => rfl
      | cons a w ih =>
        simp only [List.map_cons, List.flatMap_cons, ih]
        simp [tokCoupons]
  | .comp f g => by
      simp only [CExpr.tokens, List.flatMap_append, flatMap_tokCoupons f, flatMap_tokCoupons g, CExpr.varCoupons]
      simp [tokCoupons, compTok]
  | .tensor f g => by
      simp only [CExpr.tokens, List.flatMap_append, flatMap_tokCoupons f, flatMap_tokCoupons g, CExpr.varCoupons]
      simp [tokCoupons, tensTok]

/-- The encoding of the coupon of a variable. -/
abbrev couponBits (S : CouponSignature n) : BitEncoding (Option (Fin S.coupons)) :=
  optionBitEncoding (finBitEncoding S.coupons)

/-- **The number lookup reads every number below its bound.** -/
theorem tokenLetterProgram_run_lt (m a : ℕ) :
    (tokenLetterProgram m).run a = if h : a < m then some ⟨a, h⟩ else none := by
  simp only [tokenLetterProgram, Program.comp_run, Program.fanout_run, Program.identity_run, constant_run,
    firstOptionalValueForKey_run]
  by_cases h : a < m
  · have hi : (List.range m).idxOf a = a := by
      have := (List.nodup_range (n := m)).idxOf_getElem a (by simpa using h)
      simpa using this
    simp [hi, h]
  · simp [h]

/-- **The coupons of one token** as a program. -/
def tokCouponsProgram (S : CouponSignature n) :
    Program CToken (List (Option (Fin S.coupons))) ctokenBits (listBitEncoding (couponBits S)) := by
  let I := ctokenBits
  let CL := listBitEncoding (couponBits S)
  let rest := prodBitEncoding NB (prodBitEncoding cportBits cportBits)
  let tag : Program CToken ℕ I NB := projectFirst NB rest
  let num : Program CToken ℕ I NB := (projectFirst NB (prodBitEncoding cportBits cportBits)).comp
    (projectSecond NB rest)
  let isTag := fun i : ℕ => equal.comp (tag.fanout (constant I NB i))
  let isRead := (ofFiniteDomain (prodBitEncoding BB BB) BB fun t => t.1 || t.2).comp
    ((isTag 1).fanout (isTag 7))
  let occRes := (singletonFramedList (couponBits S)).comp ((tokenLetterProgram S.coupons).comp num)
  let sel := selectByBool CL
  exact (sel.comp ((isTag 0).fanout (occRes.fanout
    (sel.comp (isRead.fanout ((constant I CL [none]).fanout (constant I CL []))))))).transport
    (tokCoupons S) (by
      rintro ⟨tagv, numv, w, w'⟩
      simp (config := { zetaDelta := true }) only [Program.comp_run, Program.fanout_run,
        projectFirst_run, projectSecond_run, constant_run, singletonFramedList_run,
        tokenLetterProgram_run_lt, equal_run, ofFiniteDomain_run, selectByBool_run]
      unfold tokCoupons tokenCoupon
      by_cases h0 : tagv = 0
      · subst h0; simp
      · by_cases h1 : tagv = 1
        · subst h1; simp
        · by_cases h7 : tagv = 7
          · subst h7; simp
          · simp [h0, h1, h7])

/-- Running the program `tokCouponsProgram S` on `t` returns `tokCoupons S t`. -/
@[simp] theorem tokCouponsProgram_run (t : CToken) : (tokCouponsProgram S).run t = tokCoupons S t := rfl

/-- **The coupons of the variables of a token word** as a program. -/
def varCouponsProgram (S : CouponSignature n) : Program (List CToken) (List (Option (Fin S.coupons)))
    (listBitEncoding ctokenBits) (listBitEncoding (couponBits S)) :=
  (flattenFramedList (couponBits S)).comp (mapFramedList (tokCouponsProgram S))

/-- **The coupons of the variables of a compressed expression from its tokens.** -/
theorem varCouponsProgram_tokens (c : CExpr S) : (varCouponsProgram S).run c.tokens = CExpr.varCoupons c := by
  rw [← flatMap_tokCoupons c]
  simp only [varCouponsProgram, Program.comp_run, mapFramedList_run, flattenFramedList_run]
  rfl

/-! ## The right lifts of the occurrences -/

section Lifts

variable {L : ExactFieldPresentation} {R R' : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters R' R.letters H) (X : CompressedExpansion R.signature) (ws : WordProgram)

/-- There is one lift offset per variable kind. -/
theorem length_liftOffsets : ∀ c : CExpr R.signature,
    (CExpr.liftOffsets T X ws c).length = (CExpr.varKinds c).length
  | .occ _ => rfl
  | .read _ => rfl
  | .table _ _ _ => rfl
  | .identity _ => rfl
  | .cup _ => rfl
  | .cap _ => rfl
  | .select ls => by
      simp only [CExpr.liftOffsets, CExpr.varKinds]
      induction ls with
      | nil => rfl
      | cons a w ih => simp [selectOffsets, ih]
  | .comp f g => by
      simp only [CExpr.liftOffsets, CExpr.varKinds, List.length_append, length_liftOffsets f, length_liftOffsets g]
  | .tensor f g => by
      simp only [CExpr.liftOffsets, CExpr.varKinds, List.length_append, List.length_map, length_liftOffsets f,
        length_liftOffsets g]

/-- **The right lifts of the occurrences are the offsets of their variables** (Lemma 14.36): from the right lift `ρ`,
the occurrence of every occurrence variable is read at the offset of the variable times `ρ`, the output permutation of
a compressed expression being that of its output letters. -/
theorem occLifts_eq_offsets : ∀ (c : CExpr R.signature) (ρ : H),
    CExpr.occLifts (fun g => wordPerm T.σ (outLettersC X ws g)) ρ c =
      ((CExpr.varCoupons c).zip (CExpr.liftOffsets T X ws c)).map fun p => p.1.map fun k => (k, p.2.2 * ρ)
  | .occ k, ρ => by simp [CExpr.occLifts, CExpr.varCoupons, CExpr.liftOffsets]
  | .read a, ρ => by simp [CExpr.occLifts, CExpr.varCoupons, CExpr.liftOffsets]
  | .table _ _ _, _ => rfl
  | .identity _, _ => rfl
  | .cup _, _ => rfl
  | .cap _, _ => rfl
  | .select ls, ρ => by
      simp only [CExpr.occLifts, CExpr.varCoupons, CExpr.liftOffsets]
      induction ls with
      | nil => rfl
      | cons a w ih => simp [selectOffsets, ih]
  | .comp f g, ρ => by
      simp only [CExpr.occLifts, CExpr.varCoupons, CExpr.liftOffsets]
      rw [List.zip_append (by rw [CExpr.length_varCoupons, length_liftOffsets]), List.map_append,
        occLifts_eq_offsets f ρ, occLifts_eq_offsets g ρ]
  | .tensor f g, ρ => by
      simp only [CExpr.occLifts, CExpr.varCoupons, CExpr.liftOffsets]
      rw [List.zip_append (by rw [CExpr.length_varCoupons, List.length_map, length_liftOffsets]), List.map_append,
        occLifts_eq_offsets f, occLifts_eq_offsets g ρ, List.zip_map_right, List.map_map]
      congr 1
      refine List.map_congr_left fun p _ => ?_
      simp [mul_assoc]

end Lifts

/-! ## The test of the domain on the lists of the variables -/

/-- The kind of a variable from its kind index (`kindCode`). -/
def kindOfCode (K : Fin (n + 1)) : Option (Fin n) := Fin.cases none some K

/-- Decoding the code of a kind gives the kind. -/
@[simp] theorem kindOfCode_kindCode (k : Option (Fin n)) : kindOfCode (kindCode k) = k := by
  cases k <;> rfl

section Test

variable {d : ℕ} {G : Type} [One G] {H : Type} [Group H] (readers : Fin n → ℕ) (code : G ↪ Fin d)
  (natural : Fin S.coupons → H → Prop)

open Classical in
/-- **The test of one variable**: its label decodes at its kind, and at an occurrence natural at its right lift it is
the code of the identity; a missing label fails. -/
def domEntryTest (e : (Fin (n + 1) × Option (Fin S.coupons × H)) × Option (Fin d)) : Bool :=
  match e.2 with
  | none => false
  | some t => decide (LabelDecodesL readers code (kindOfCode e.1.1) t ∧
      ∀ k ρ, e.1.2 = some (k, ρ) → natural k ρ → t = code 1)

omit [Group H] in
/-- The domain entry test holds exactly when the label decodes and the occurrence is natural. -/
theorem domEntryTest_some (k : Option (Fin n)) (o : Option (Fin S.coupons × H)) (t : Fin d) :
    domEntryTest readers code natural ((kindCode k, o), some t) = true ↔
      LabelDecodesL readers code k t ∧ ∀ k' ρ, o = some (k', ρ) → natural k' ρ → t = code 1 := by
  simp [domEntryTest]

/-- **The domain is the test of every variable** on the list of the kinds, the occurrences with their right lifts and
the labels of the variables, the tuple having one label per variable. -/
theorem routeDom_iff_entries (outP : CExpr S → H) (c : CExpr S) (y : List (Fin d)) :
    RouteDom readers code natural outP c y ↔ y.length = (CExpr.varKinds c).length ∧
      ∀ e ∈ (((CExpr.varKinds c).map kindCode).zip (CExpr.occLifts outP 1 c)).zip (y.map some),
        domEntryTest readers code natural e = true := by
  have hlo := CExpr.length_occLifts outP 1 c
  constructor
  · rintro ⟨hl, hdec, hnat⟩
    refine ⟨hl, ?_⟩
    rintro ⟨⟨K, o⟩, ot⟩ he
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp he
    simp only [List.getElem?_zip_eq_some, List.getElem?_map, Option.map_eq_some_iff] at hj
    obtain ⟨⟨⟨k, hk, rfl⟩, ho⟩, ⟨t, ht, rfl⟩⟩ := hj
    refine (domEntryTest_some readers code natural k o t).mpr ⟨hdec j k t hk ht, fun k' ρ hko hn => ?_⟩
    subst hko
    have h1 := hnat j k' ρ ho hn
    rw [ht] at h1
    exact Option.some.inj h1
  · rintro ⟨hl, hall⟩
    refine ⟨hl, fun j k t hk ht => ?_, fun j k ρ ho hn => ?_⟩
    · obtain ⟨hj, -⟩ := List.getElem?_eq_some_iff.mp hk
      have hj' : j < (CExpr.occLifts outP 1 c).length := by rw [hlo]; exact hj
      have hmem : ((kindCode k, (CExpr.occLifts outP 1 c)[j]), some t) ∈
          (((CExpr.varKinds c).map kindCode).zip (CExpr.occLifts outP 1 c)).zip (y.map some) :=
        List.mem_iff_getElem?.mpr ⟨j, by simp [List.getElem?_zip_eq_some, hk, ht, List.getElem?_eq_getElem hj']⟩
      exact ((domEntryTest_some readers code natural k _ t).mp (hall _ hmem)).1
    · obtain ⟨hj, -⟩ := List.getElem?_eq_some_iff.mp ho
      have hk : j < (CExpr.varKinds c).length := by rw [← hlo]; exact hj
      have hy : j < y.length := by rw [hl]; exact hk
      have hmem : ((kindCode (CExpr.varKinds c)[j], some (k, ρ)), some y[j]) ∈
          (((CExpr.varKinds c).map kindCode).zip (CExpr.occLifts outP 1 c)).zip (y.map some) :=
        List.mem_iff_getElem?.mpr ⟨j, by
          simp [List.getElem?_zip_eq_some, ho, List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hy]⟩
      rw [List.getElem?_eq_getElem hy,
        ((domEntryTest_some readers code natural _ _ _).mp (hall _ hmem)).2 k ρ rfl hn]

end Test

/-! ## The programs -/

section Programs

variable {L : ExactFieldPresentation} {R R' : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters R' R.letters H) (X : CompressedExpansion R.signature)
  (letterP : Program (ℕ × Bool) ℕ PB NB) (letter_run : ∀ x, letterP.run x = (X.letterOf x).val)

/-- **The offsets of the variables of the text**, from the tokens of the compressed expression and its word program:
the offsets on top of the stack after one pass over the tokens. -/
def liftOffsetsProgram : Program (List CToken × WordProgram) (List (Option (Fin R.letters) × H))
    (prodBitEncoding (listBitEncoding ctokenBits) (listBitEncoding wordNodeBits)) (offsetListBits R.letters H) :=
  let I := prodBitEncoding (listBitEncoding ctokenBits) (listBitEncoding wordNodeBits)
  let toks : Program _ (List CToken) I (listBitEncoding ctokenBits) := projectFirst _ _
  let ws : Program _ WordProgram I (listBitEncoding wordNodeBits) := projectSecond _ _
  let table := (wordPermTableProgram T X letterP letter_run).comp ws
  let annotated : Program _ (List (CToken × H)) I (listBitEncoding (tokenLiftBits H)) :=
    (mapFramedList (tokenEntryProgram T)).comp ((attachRetainedToFramedList ctokenBits (liftTableBits H)).comp
      (toks.fanout table))
  let stack := (liftFoldProgram (R := R) (H := H)).comp ((constant I (offsetStackBits R.letters H) []).fanout annotated)
  let top := (selectFramedListGetD (stackEntryBits R.letters H) (1, [])).comp ((constant I NB 0).fanout stack)
  (projectSecond (liftBits H) (offsetListBits R.letters H)).comp top

/-- **The program lists the offsets of the variables.** -/
theorem liftOffsetsProgram_run (c : CExpr R.signature) (ws : WordProgram) :
    (liftOffsetsProgram T X letterP letter_run).run (c.tokens, ws) = CExpr.liftOffsets T X ws c := by
  have ha : (c.tokens.map fun t => (tokenEntryProgram T).run (t, wordPermTable T X ws)) =
      c.tokens.map fun t => (t, tokenPerm T X ws t) := by
    refine List.map_congr_left fun t _ => ?_
    simp only [tokenEntryProgram, Program.fanout_run, projectFirst_run, tokenPermProgram_run, tokenPermOf_table]
  have h := foldl_liftOffsetStep_tokens T X ws c [] []
  rw [List.append_nil] at h
  simp only [liftOffsetsProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    constant_run, wordPermTableProgram_run, attachRetainedToFramedList_run, mapFramedList_run, List.map_map,
    Function.comp_def, ha, liftFoldProgram_run, selectFramedListGetD_run]
  rw [h]
  rfl

/-- The encoding of an occurrence with its right lift. -/
abbrev occLiftBits (m : ℕ) (H : Type) [Fintype H] : BitEncoding (Option (Fin m × H)) :=
  optionBitEncoding (prodBitEncoding (finBitEncoding m) (liftBits H))

/-- The occurrence of a variable with its offset, as a program. -/
def occEntryProgram : Program (Option (Fin R.signature.coupons) × (Option (Fin R.letters) × H))
    (Option (Fin R.signature.coupons × H)) (prodBitEncoding (couponBits R.signature) (offsetBits R.letters H))
    (occLiftBits R.signature.coupons H) :=
  ofFiniteDomain _ _ fun p => p.1.map fun k => (k, p.2.2)

/-- **The occurrences of the variables with their right lifts**, from the root lift `1`, as a program. -/
def occsProgram : Program (List CToken × WordProgram) (List (Option (Fin R.signature.coupons × H)))
    (prodBitEncoding (listBitEncoding ctokenBits) (listBitEncoding wordNodeBits))
    (listBitEncoding (occLiftBits R.signature.coupons H)) :=
  (mapFramedList (occEntryProgram (R := R) (H := H))).comp
    ((zipFramedListsWithDefault (couponBits R.signature) (offsetBits R.letters H) (none, 1)).comp
      (((varCouponsProgram R.signature).comp (projectFirst _ _)).fanout (liftOffsetsProgram T X letterP letter_run)))

/-- **The program lists the occurrences of the variables with their right lifts.** -/
theorem occsProgram_run (c : CExpr R.signature) (ws : WordProgram) :
    (occsProgram T X letterP letter_run).run (c.tokens, ws) =
      CExpr.occLifts (fun g => wordPerm T.σ (outLettersC X ws g)) 1 c := by
  simp only [occsProgram, Program.comp_run, Program.fanout_run, projectFirst_run, varCouponsProgram_tokens,
    liftOffsetsProgram_run, mapFramedList_run]
  rw [zipFramedListsWithDefault_eq_zip_of_length_eq _ _ _ _ _
    ((CExpr.length_varCoupons c).trans (length_liftOffsets T X ws c).symm), occLifts_eq_offsets]
  refine List.map_congr_left fun p _ => ?_
  simp [occEntryProgram]

/-- The labels of a tuple of numbers, as a program. -/
def tupleLabelsProgram (d : ℕ) : Program (List ℕ) (List (Option (Fin d))) (listBitEncoding NB)
    (listBitEncoding (optionBitEncoding (finBitEncoding d))) :=
  mapFramedList (tokenLetterProgram d)

/-- Running the program `tupleLabelsProgram d` on `(y.map Fin.val)` returns `y.map some`. -/
theorem tupleLabelsProgram_run {d : ℕ} (y : List (Fin d)) :
    (tupleLabelsProgram d).run (y.map Fin.val) = y.map some := by
  simp only [tupleLabelsProgram, mapFramedList_run, List.map_map]
  refine List.map_congr_left fun t _ => ?_
  simp [tokenLetterProgram_run_lt, t.isLt]

/-- The encoding of the input of the domain program: the tokens, the word program and the tuple of labels as
numbers. -/
abbrev domInputBits : BitEncoding (List CToken × WordProgram × List ℕ) :=
  prodBitEncoding (listBitEncoding ctokenBits) (prodBitEncoding (listBitEncoding wordNodeBits) (listBitEncoding NB))

variable {d : ℕ} {G : Type} [One G] (readers : Fin R.letters → ℕ) (code : G ↪ Fin d)
  (natural : Fin R.signature.coupons → H → Prop)

/-- **The test of the domain of the entry** as a program (Section 14), from the tokens of the compressed expression,
its word program and the tuple of labels as numbers: as many labels as variables, and the test of every variable. -/
def domainProgram : Program (List CToken × WordProgram × List ℕ) Bool domInputBits BB :=
  let I := domInputBits
  let KB := kindBits R.letters
  let OB := occLiftBits R.signature.coupons H
  let YB := optionBitEncoding (finBitEncoding d)
  let toks : Program _ (List CToken) I (listBitEncoding ctokenBits) := projectFirst _ _
  let rest : Program _ (WordProgram × List ℕ) I
      (prodBitEncoding (listBitEncoding wordNodeBits) (listBitEncoding NB)) := projectSecond _ _
  let tw : Program _ (List CToken × WordProgram) I
      (prodBitEncoding (listBitEncoding ctokenBits) (listBitEncoding wordNodeBits)) :=
    toks.fanout ((projectFirst _ _).comp rest)
  let ys : Program _ (List ℕ) I (listBitEncoding NB) := (projectSecond _ _).comp rest
  let ks : Program _ (List (Fin (R.letters + 1))) I (kindListBits R.letters) := (varKindsProgram R.letters).comp toks
  let occs := (occsProgram T X letterP letter_run).comp tw
  let pairs := (zipFramedListsWithDefault KB OB none).comp (ks.fanout occs)
  let entries := (zipFramedListsWithDefault (prodBitEncoding KB OB) YB none).comp
    (pairs.fanout ((tupleLabelsProgram d).comp ys))
  let tests := (mapFramedList (ofFiniteDomain (prodBitEncoding (prodBitEncoding KB OB) YB) BB
    (domEntryTest readers code natural))).comp entries
  let lenOK := equal.comp (((lengthFramedList NB).comp ys).fanout ((lengthFramedList KB).comp ks))
  andBoolProgram.comp (lenOK.fanout (allBoolFramedListProgram.comp tests))

/-- **The program tests the domain of the entry** at the lifts from the root lift `1`, the output permutation of a
compressed expression being that of its output letters (`outPerm_expandVars`). -/
theorem domainProgram_run (c : CExpr R.signature) (ws : WordProgram) (y : List (Fin d)) :
    (domainProgram T X letterP letter_run readers code natural).run (c.tokens, ws, y.map Fin.val) = true ↔
      RouteDom readers code natural (fun g => wordPerm T.σ (outLettersC X ws g)) c y := by
  rw [routeDom_iff_entries]
  have hk : ((CExpr.varKinds c).map kindCode).length =
      (CExpr.occLifts (fun g => wordPerm T.σ (outLettersC X ws g)) 1 c).length := by
    rw [List.length_map, CExpr.length_occLifts]
  simp only [domainProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    varKindsProgram_tokens, occsProgram_run, tupleLabelsProgram_run, lengthFramedList_run, equal_run,
    andBoolProgram_run, Bool.and_eq_true, decide_eq_true_eq, List.length_map, mapFramedList_run,
    allBoolFramedListProgram_eq_true_iff, List.forall_mem_map, ofFiniteDomain_run]
  rw [zipFramedListsWithDefault_eq_zip_of_length_eq _ _ _ _ _ hk]
  by_cases hl : y.length = (CExpr.varKinds c).length
  · rw [zipFramedListsWithDefault_eq_zip_of_length_eq _ _ _ _ _ (by simp [List.length_zip, hl, ← hk])]
  · simp [hl]

end Programs

/-! ## The route -/

section Route

variable {V : Type} [Fintype V] [DecidableEq V] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ} (TD : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)) {L : ExactFieldPresentation}
  [StarRing L.K] {f : ℂ → L.K} {conj : L.K →+* L.K} (s : Letter → Equiv.Perm V)
  (C : EvenDatumCore K' e names dimOf) (T : ReplayTable L.K) (rail : Letter → Bool)
  (table : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)))
  {NT : NodeTables (C.datum f conj).signature} {d : ℕ} {G : Type} [One G]
  (readers : Fin (C.datum f conj).letters → ℕ) (code : G ↪ Fin d)
  (natural : Fin (C.datum f conj).signature.coupons → Equiv.Perm V → Prop)

end Route

end SymPlGH.Record.Direct
