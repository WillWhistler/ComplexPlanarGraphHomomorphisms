module

public import SymPlGH.Evaluation.Odd.Record.Expansion
public import SymPlGH.Evaluation.Odd.Record.Perimeter
public import SymPlGH.Evaluation.Odd.Record.Entry
public import SymPlGH.Evaluation.Odd.Record.BendingDatumMatrices

/-!
# Layers of the expanded diagram on words of legs

See Section 15. A word of legs is a list of labels
`bs` (a shore and a degree on the shore, `LegLabel`), read as the letters `legs T bs`. A layer applies one
coupon of the expansion table at one position of the word (`growAt`); the state after it is represented by the
function of colours `insertValue p u v G F` (`represents_growAt`). Every off-tree leg of the left shore is mapped
across its edge (`edgeAll`, Lemma 15.7: each edge is replaced by one U), which relabels it (`relabel`); the word is then
closed by the genuine caps of the letters in a cap order (`capSys`, Lemma 15.18: capped by the genuine dualities),
which closes it when the caps empty the word.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TwoSorted
open scoped BigOperators

variable {L : ExactFieldPresentation}

namespace RecordDatum

variable (R : RecordDatum L)

/-- A coupon of the datum as a coupon type of the signature. -/
def sigCoupon (k : Fin R.coupons) : Fin R.signature.coupons :=
  ⟨k.val, by simp only [signature]; omega⟩

/-- The signature input of a datum coupon is its input. -/
theorem sigCoupon_input (k : Fin R.coupons) : R.signature.input (R.sigCoupon k) = R.couponIn k := by
  simp [signature, sigCoupon]

/-- The signature output of a datum coupon is its output. -/
theorem sigCoupon_output (k : Fin R.coupons) : R.signature.output (R.sigCoupon k) = R.couponOut k := by
  simp [signature, sigCoupon]

/-- A coupon given by `G` stays given by `G` after casting its words, with the colours read along
the casts. -/
theorem givenBy_cast {q : ℕ} {u u' v v' : List (Fin R.letters)} (eu : u = u') (ev : v = v')
    (p : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim u) L.K =
      Matrix (WordIdx R.letterDim v') (WordIdx R.letterDim u') L.K)
    (M : Matrix (WordIdx R.letterDim v') (WordIdx R.letterDim u') L.K)
    (G : List (Fin q) → List (Fin q) → L.K)
    (hM : ∀ (hu : ∀ b ∈ u', R.letterDim b = q) (hv : ∀ b ∈ v', R.letterDim b = q) yv z,
      M yv z = G (colours v' hv yv) (colours u' hu z)) :
    ∀ (hu : ∀ b ∈ u, R.letterDim b = q) (hv : ∀ b ∈ v, R.letterDim b = q) yv z,
      (Eq.mpr p M) yv z = G (colours v hv yv) (colours u hu z) := by
  subst eu ev
  exact hM

/-- The coupon type of a datum coupon is given by its matrix on colours. -/
theorem givenBy_sigCoupon {q : ℕ} (k : Fin R.coupons) (G : List (Fin q) → List (Fin q) → L.K)
    (hM : ∀ (hu : ∀ b ∈ R.couponIn k, R.letterDim b = q)
      (hv : ∀ b ∈ R.couponOut k, R.letterDim b = q) yv z,
      R.coupon k yv z = G (colours _ hv yv) (colours _ hu z)) :
    GivenBy R.signatureMat (Expr.coupon (R.sigCoupon k)) G := by
  intro hu hv yv z
  have hk : (R.sigCoupon k).val < R.coupons := k.2
  simp only [Expr.value, signatureMat, hk, ↓reduceDIte]
  exact givenBy_cast R (R.sigCoupon_input k) rfl _ _ G
    (givenBy_cast R rfl (R.sigCoupon_output k) _ _ G hM) hu hv yv z

/-- The colours of a coupon matrix read on given words are those of the coupon. -/
theorem coupon_colours {q : ℕ} (k : Fin R.coupons) {u v : List (Fin R.letters)}
    (hin : R.couponIn k = u) (hout : R.couponOut k = v) (G : List (Fin q) → List (Fin q) → L.K)
    (hG : ∀ (hu : ∀ b ∈ u, R.letterDim b = q) (hv : ∀ b ∈ v, R.letterDim b = q) yv z,
      R.couponMatrix k hin hout yv z = G (colours v hv yv) (colours u hu z)) :
    ∀ (hu : ∀ b ∈ R.couponIn k, R.letterDim b = q)
      (hv : ∀ b ∈ R.couponOut k, R.letterDim b = q) yv z,
      R.coupon k yv z = G (colours _ hv yv) (colours _ hu z) := by
  subst hin hout
  exact hG

/-- A coupon given by its matrix on colours is so given on any input and output words. -/
theorem couponMatrix_colours {q : ℕ} (k : Fin R.coupons) {u v : List (Fin R.letters)}
    (hin : R.couponIn k = u) (hout : R.couponOut k = v) (G : List (Fin q) → List (Fin q) → L.K)
    (hG : ∀ (hu : ∀ b ∈ R.couponIn k, R.letterDim b = q)
      (hv : ∀ b ∈ R.couponOut k, R.letterDim b = q) yv z,
      R.coupon k yv z = G (colours _ hv yv) (colours _ hu z)) :
    ∀ (hu : ∀ b ∈ u, R.letterDim b = q) (hv : ∀ b ∈ v, R.letterDim b = q) yv z,
      R.couponMatrix k hin hout yv z = G (colours v hv yv) (colours u hu z) := by
  subst hin hout
  exact hG

/-- The cap coupon of a letter in the signature: the genuine duality `[bᵛ, b] → []`. -/
def capSig (b : Fin R.letters) : Fin R.signature.coupons :=
  ⟨R.coupons + R.letters + b.val, by
    show R.coupons + R.letters + b.val < R.coupons + R.letters + R.letters
    omega⟩

/-- The cap of the letter `b` in the signature has input `[bᵛ, b]`. -/
theorem capSig_input (b : Fin R.letters) : R.signature.input (R.capSig b) = [R.dual b, b] := by
  have : ¬R.coupons + R.letters + b.val < R.coupons := by omega
  have hb : (⟨R.coupons + R.letters + b.val - R.coupons - R.letters, by omega⟩ : Fin R.letters) = b := by
    ext; simp only; omega
  simp [signature, capSig, this, hb]

/-- The cap of a letter in the signature has empty output. -/
theorem capSig_output (b : Fin R.letters) : R.signature.output (R.capSig b) = [] := by
  have : ¬R.coupons + R.letters + b.val < R.coupons := by omega
  simp [signature, capSig, this]

/-- `Eq.mpr h b` is heterogeneously equal to `b`. -/
alias mpr_heq_self := SymPlGH.Evaluation.Odd.Record.heq_mpr

/-- The signature matrix of the cap of a letter is the cap. -/
theorem signatureMat_capSig (b : Fin R.letters) : HEq (R.signatureMat (R.capSig b)) (R.cap b) := by
  have h1 : ¬(R.capSig b).val < R.coupons := by simp [capSig]; omega
  have h2 : ¬(R.capSig b).val < R.coupons + R.letters := by simp [capSig]
  have hb : (⟨(R.capSig b).val - R.coupons - R.letters, by
      have := (R.capSig b).2; simp only [signature] at this; omega⟩ : Fin R.letters) = b := by
    ext; simp [capSig]; omega
  simp only [signatureMat, h1, h2, dite_false]
  exact (mpr_heq_self _ _).trans ((mpr_heq_self _ _).trans (congr_arg_heq R.cap hb))

/-- The cap coupon of a letter is given by the cap of the letter on colours. -/
theorem givenBy_capSig {q : ℕ} (b : Fin R.letters) (G : List (Fin q) → List (Fin q) → L.K)
    (hM : ∀ (hu : ∀ c ∈ [R.dual b, b], R.letterDim c = q) (yv : WordIdx R.letterDim []) z,
      R.cap b yv z = G [] (colours _ hu z)) :
    GivenBy R.signatureMat (Expr.coupon (R.capSig b)) G := by
  have key : ∀ (u v : List (Fin R.letters)) (eu : u = [R.dual b, b]) (ev : v = [])
      (M : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim u) L.K), HEq M (R.cap b) →
      ∀ (hu : ∀ c ∈ u, R.letterDim c = q) (hv : ∀ c ∈ v, R.letterDim c = q) yv z,
        M yv z = G (colours v hv yv) (colours u hu z) := by
    rintro u v rfl rfl M hM' hu hv yv z
    obtain rfl := eq_of_heq hM'
    exact hM hu yv z
  intro hu hv yv z
  exact key _ _ (R.capSig_input b) (R.capSig_output b) _ (R.signatureMat_capSig b) hu hv yv z

end RecordDatum

/-- A label of a leg letter: a shore and a degree on the shore (Lemma 15.7: the actual degree on its shore). -/
abbrev LegLabel (N : ℕ) : Type := Bool × Degree N

/-- The label of a leg `l(s,-1)`: the degree `-1` at its vertex. -/
def legLabel (N : ℕ) (s : Bool) : LegLabel N := (s, Degree.negOne)

/-- The shore of the label at a position (`false` off the word). -/
def shoreAt {N : ℕ} (bs : List (LegLabel N)) (i : ℕ) : Bool :=
  (bs[i]?.map Prod.fst).getD false

/-- **The labels after the edge maps of the left shore**: a leg `l(false,-1)` becomes `l(true,1)`, of degree `+1`. -/
def relabel {N : ℕ} (ℓ : LegLabel N) : LegLabel N := if ℓ = legLabel N false then (true, Degree.one) else ℓ

namespace ExpansionTable

variable {R : RecordDatum L} {q : ℕ} {Pr : Presentation q q} {Res : ResiduePalette Pr} {N : ℕ} [NeZero N]
  {embed : Pr.field.K →+* L.K}
variable (T : ExpansionTable R Pr Res N embed)

/-- The letter of a label. -/
def letter (ℓ : LegLabel N) : Fin R.letters := T.legLetter ℓ.1 ℓ.2

/-- The letters of a word of labels. -/
def legs (bs : List (LegLabel N)) : List (Fin R.letters) := bs.map T.letter

/-- Every leg letter has dimension `q`. -/
theorem legs_dim (bs : List (LegLabel N)) : ∀ b ∈ T.legs bs, R.letterDim b = q := by
  intro b hb
  obtain ⟨ℓ, -, rfl⟩ := List.mem_map.mp hb
  exact T.legDim ℓ.1 ℓ.2

/-- The legs of a concatenation of labels are the concatenation of the legs. -/
theorem legs_append (bs bs' : List (LegLabel N)) : T.legs (bs ++ bs') = T.legs bs ++ T.legs bs' :=
  List.map_append

/-- The legs split at a label position into the legs before, the letter there, and the legs after.
-/
theorem legs_split {bs : List (LegLabel N)} {p : ℕ} {ℓ : LegLabel N} (h : bs[p]? = some ℓ) :
    T.legs bs = T.legs (bs.take p) ++ [T.letter ℓ] ++ T.legs (bs.drop (p + 1)) := by
  obtain ⟨hp, hs⟩ := List.getElem?_eq_some_iff.mp h
  have e : bs = bs.take p ++ ℓ :: bs.drop (p + 1) := by
    conv_lhs => rw [← List.take_append_drop p bs]
    rw [List.drop_eq_getElem_cons hp, hs]
  conv_lhs => rw [e]
  simp [legs]

/-- The legs of the first `p` labels have length `p`. -/
theorem length_take_of_getElem? {bs : List (LegLabel N)} {p : ℕ} {ℓ : LegLabel N}
    (h : bs[p]? = some ℓ) : (T.legs (bs.take p)).length = p := by
  obtain ⟨hp, -⟩ := List.getElem?_eq_some_iff.mp h
  simp [legs]
  omega

/-- A state on a word of legs. -/
abbrev Build := Σ bs : List (LegLabel N), Expr R.signature [] (T.legs bs)

/-- **One layer**: the coupon `k` from the letter of the label `ℓ` to the letters of `v`,
applied at position `p` if the label there is `ℓ`. -/
def growAt (B : T.Build) (p : ℕ) (ℓ : LegLabel N) (k : Fin R.coupons)
    (hin : R.couponIn k = [T.letter ℓ]) (v : List (LegLabel N)) (hout : R.couponOut k = T.legs v) :
    T.Build :=
  if h : B.1[p]? = some ℓ then
    ⟨B.1.take p ++ v ++ B.1.drop (p + 1),
      recast (by rw [R.sigCoupon_output, hout, legs_append, legs_append])
        (Expr.comp (recast (T.legs_split h) B.2)
          (Expr.tensor (Expr.tensor (Expr.id (T.legs (B.1.take p)))
            (couponAt (R.sigCoupon k) ((R.sigCoupon_input k).trans hin)))
            (Expr.id (T.legs (B.1.drop (p + 1))))))⟩
  else B

/-- Growing at a matching label replaces it by the new labels. -/
theorem growAt_fst (B : T.Build) (p : ℕ) (ℓ : LegLabel N) (k : Fin R.coupons)
    (hin : R.couponIn k = [T.letter ℓ]) (v : List (LegLabel N)) (hout : R.couponOut k = T.legs v) :
    (T.growAt B p ℓ k hin v hout).1 =
      if B.1[p]? = some ℓ then B.1.take p ++ v ++ B.1.drop (p + 1) else B.1 := by
  unfold growAt
  split_ifs <;> rfl

/-- Growing at a label inserts the coupon value into the represented function. -/
theorem represents_growAt (B : T.Build) (p : ℕ) (ℓ : LegLabel N) (k : Fin R.coupons)
    (hin : R.couponIn k = [T.letter ℓ]) (v : List (LegLabel N)) (hout : R.couponOut k = T.legs v)
    (F : List (Fin q) → L.K) (hB : Represents R.signatureMat B.2 F)
    (G : List (Fin q) → List (Fin q) → L.K)
    (hG : ∀ (hu : ∀ b ∈ [T.letter ℓ], R.letterDim b = q)
      (hv : ∀ b ∈ T.legs v, R.letterDim b = q) yv z,
      R.couponMatrix k hin hout yv z = G (colours _ hv yv) (colours _ hu z)) :
    Represents R.signatureMat (T.growAt B p ℓ k hin v hout).2
      (if B.1[p]? = some ℓ then insertValue p 1 v.length G F else F) := by
  unfold growAt
  by_cases h : B.1[p]? = some ℓ
  · rw [dite_of_pos h, ite_of_pos h]
    apply represents_recast
    have hg : GivenBy R.signatureMat
        (couponAt (R.sigCoupon k) ((R.sigCoupon_input k).trans hin)) G :=
      givenBy_couponAt _ _ _ (R.givenBy_sigCoupon k G (R.coupon_colours k hin hout G hG))
    have hu : ∀ b ∈ [T.letter ℓ], R.letterDim b = q := by simp [letter, T.legDim]
    have := represents_insert R.signatureMat (l := T.legs (B.1.take p))
      (r := T.legs (B.1.drop (p + 1))) hu _ F (represents_recast _ (T.legs_split h) hB) _ G hg
    have e1 : (T.legs (B.1.take p)).length = p := T.length_take_of_getElem? h
    have e2 : (R.signature.output (R.sigCoupon k)).length = v.length := by
      rw [R.sigCoupon_output, hout, legs, List.length_map]
    rw [e1, e2] at this
    exact this
  · rw [dite_of_neg h, ite_of_neg h]
    exact hB

/-! ## The edge maps of the off-tree legs -/

/-- The input of the edge map is the leg letter of the false label. -/
theorem edgeMap_in_legs : R.couponIn (T.edgeMap false) = [T.letter (legLabel N false)] :=
  T.edgeMap_in false

/-- The output of the edge map is the legs of the true degree-one label. -/
theorem edgeMap_out_legs : R.couponOut (T.edgeMap false) = T.legs [(true, Degree.one)] := by
  rw [T.edgeMap_out]
  rfl

/-- The edge map of the left shore at position `p`, on a leg `l(false,-1)`. -/
def edgeStep (B : T.Build) (p : ℕ) : T.Build :=
  T.growAt B p (legLabel N false) (T.edgeMap false) T.edgeMap_in_legs [(true, Degree.one)] T.edgeMap_out_legs

/-- The edge maps of the left shore at the positions below `p`. -/
def edgesUpTo (B : T.Build) (p : ℕ) : T.Build := (List.range p).foldl T.edgeStep B

/-- Making edges up to position zero changes nothing. -/
theorem edgesUpTo_zero (B : T.Build) : T.edgesUpTo B 0 = B := rfl

/-- Making edges up to `p + 1` is making them up to `p` and then the edge step at `p`. -/
theorem edgesUpTo_succ (B : T.Build) (p : ℕ) : T.edgesUpTo B (p + 1) = T.edgeStep (T.edgesUpTo B p) p := by
  simp [edgesUpTo, List.range_succ, List.foldl_append]

/-- **The edge maps of the off-tree legs** (Lemma 15.7: each edge is replaced by one U): the edge map of the left shore
on every leg `l(false,-1)` of the word. -/
def edgeAll (B : T.Build) : T.Build := T.edgesUpTo B B.1.length

omit [NeZero N] in
/-- Relabelling fixes every label other than the false label. -/
theorem relabel_ne {ℓ : LegLabel N} (h : ℓ ≠ legLabel N false) : relabel ℓ = ℓ := by
  simp [relabel, h]

/-- After making edges up to `p`, the labels below `p` are relabelled. -/
theorem edgesUpTo_fst (B : T.Build) : ∀ p,
    (T.edgesUpTo B p).1 = B.1.mapIdx (fun j ℓ => if j < p then relabel ℓ else ℓ)
  | 0 => by
    rw [edgesUpTo_zero]
    apply List.ext_getElem (by simp)
    intro j h1 h2
    simp
  | p + 1 => by
    rw [edgesUpTo_succ, edgeStep, growAt_fst, edgesUpTo_fst B p]
    set f : ℕ → LegLabel N → LegLabel N := fun j ℓ => if j < p then relabel ℓ else ℓ with hf
    by_cases hp : p < B.1.length
    · have hXp : (B.1.mapIdx f)[p]? = some B.1[p] := by simp [hf, hp]
      have hlen : p < (B.1.mapIdx f).length := by simpa using hp
      have hset : ∀ a, (B.1.mapIdx f).take p ++ [a] ++ (B.1.mapIdx f).drop (p + 1) =
          (B.1.mapIdx f).set p a := by
        intro a
        rw [List.set_eq_take_append_cons_drop]; simp only [hlen, ↓reduceIte]
        simp
      have target : B.1.mapIdx (fun j ℓ => if j < p + 1 then relabel ℓ else ℓ) =
          (B.1.mapIdx f).set p (relabel B.1[p]) := by
        apply List.ext_getElem (by simp)
        intro j h1 h2
        rw [List.getElem_set]
        simp only [List.getElem_mapIdx, hf]
        by_cases hj : p = j
        · subst hj
          simp
        · simp only [hj, ↓reduceIte]
          by_cases hjp : j < p
          · simp [hjp, show j < p + 1 by omega]
          · simp [hjp, show ¬j < p + 1 by omega]
      rw [hXp, target]
      by_cases hb : B.1[p] = legLabel N false
      · simp only [hb, ↓reduceIte]
        rw [hset]
        simp [relabel]
      · simp only [Option.some.injEq, hb, ↓reduceIte]
        rw [relabel_ne hb]
        conv_lhs => rw [← List.set_getElem_self hlen]
        congr 1
        simp [hf]
    · have hXp : (B.1.mapIdx f)[p]? = none := by simp; omega
      rw [hXp]
      simp only [reduceCtorEq, ↓reduceIte]
      apply List.ext_getElem (by simp)
      intro j h1 h2
      simp only [List.getElem_mapIdx, hf]
      simp at h1
      simp [show j < p by omega, show j < p + 1 by omega]

/-- After making all edges, every label is relabelled. -/
theorem edgeAll_fst (B : T.Build) : (T.edgeAll B).1 = B.1.map relabel := by
  rw [edgeAll, T.edgesUpTo_fst B]
  apply List.ext_getElem (by simp)
  intro j h1 h2
  simp at h1
  simp [h1]

/-! ## Closing the word of legs -/

/-- The letter whose cap closes the relabelled legs of a cap of the shore `s`: the letter of its second leg. -/
def capLetter (s : Bool) : Fin R.letters := T.letter (relabel (legLabel N (!s)))

/-- The input of a cap letter is the two relabelled leg letters. -/
theorem capLetter_legs (s : Bool) :
    R.signature.input (R.capSig (T.capLetter s)) = T.legs [relabel (legLabel N s), relabel (legLabel N (!s))] := by
  rw [R.capSig_input]
  cases s <;> simp [capLetter, relabel, legLabel, letter, legs, T.dualCharge, Degree.neg_one_eq,
    Degree.neg_negOne_eq]

/-- The condition of a cap at position `i`: legs of the two shores at `i` and `i + 1`. -/
def CapAt (bs : List (LegLabel N)) (i : ℕ) : Prop :=
  bs[i]? = some (legLabel N (shoreAt bs i)) ∧ bs[i + 1]? = some (legLabel N (!shoreAt bs i))

instance (bs : List (LegLabel N)) (i : ℕ) : Decidable (CapAt bs i) := by
  unfold CapAt
  infer_instance

omit [NeZero N] in
/-- A list with the pair `a, b` at `i` splits around it. -/
theorem cap_split_list {bs : List (LegLabel N)} {i : ℕ} {a b : LegLabel N}
    (h : bs[i]? = some a ∧ bs[i + 1]? = some b) : bs = bs.take i ++ [a, b] ++ bs.drop (i + 2) := by
  obtain ⟨hi, ha⟩ := List.getElem?_eq_some_iff.mp h.1
  obtain ⟨hi1, hb⟩ := List.getElem?_eq_some_iff.mp h.2
  conv_lhs => rw [← List.take_append_drop i bs]
  rw [List.drop_eq_getElem_cons hi, List.drop_eq_getElem_cons hi1, ha, hb]
  simp

/-- The legs of a relabelled list split around a pair at `i`. -/
theorem legs_relabel_split {bs : List (LegLabel N)} {i : ℕ} {a b : LegLabel N}
    (h : bs[i]? = some a ∧ bs[i + 1]? = some b) :
    T.legs (bs.map relabel) = T.legs ((bs.take i).map relabel) ++ T.legs [relabel a, relabel b] ++
      T.legs ((bs.drop (i + 2)).map relabel) := by
  conv_lhs => rw [cap_split_list h]
  simp [legs]

/-- **The cap system** on the relabelled legs: at each listed position `i` with legs `s, !s` there, the genuine cap
of the letter of the relabelled second leg; listed positions elsewhere are skipped; the word is closed when it is empty
at the end. -/
def capSys : (bs : List (LegLabel N)) → List ℕ → Option (Expr R.signature (T.legs (bs.map relabel)) [])
  | bs, [] => if h : bs = [] then some (recastDom (by rw [h]; rfl) (Expr.id [])) else none
  | bs, i :: rest =>
      if h : CapAt bs i then
        (capSys (bs.take i ++ bs.drop (i + 2)) rest).map fun c =>
          recastDom (by rw [T.capLetter_legs, ← T.legs_relabel_split h])
            (Expr.comp (Expr.tensor (Expr.tensor (Expr.id (T.legs ((bs.take i).map relabel)))
                (capAt (R.capSig (T.capLetter (shoreAt bs i))) (R.capSig_output _)))
                (Expr.id (T.legs ((bs.drop (i + 2)).map relabel))))
              (recastDom (by rw [List.map_append, legs_append, List.append_nil]) c))
      else capSys bs rest

/-- Every cap system built from the labels is a cap system. -/
theorem isCapSystem_capSys : ∀ (bs : List (LegLabel N)) (pos : List ℕ)
    (c : Expr R.signature (T.legs (bs.map relabel)) []), T.capSys bs pos = some c → IsCapSystem c
  | bs, [], c, h => by
    unfold capSys at h
    split_ifs at h with hb
    · cases h
      subst hb
      exact IsCapSystem.done
  | bs, i :: rest, c, h => by
    unfold capSys at h
    split_ifs at h with hc
    · obtain ⟨c', hc', rfl⟩ := Option.map_eq_some_iff.mp h
      exact isCapSystem_recastDom _ (IsCapSystem.cap _ _ _
        (isCapSystem_recastDom _ (isCapSystem_capSys _ rest c' hc')))
    · exact isCapSystem_capSys bs rest c h

/-! ## The value of the cap system -/

/-- The unit state and the counits on colours. -/
def gOne : List (Fin q) → List (Fin q) → L.K := fun _ _ => 1

/-- The value of an off-tree edge on colours, `q^{-1/2} H` at the colours of its two ends. -/
def gCap (s : Bool) : List (Fin q) → List (Fin q) → L.K := fun _ inp =>
  match inp with
  | [x, y] => T.invRoot * embed (blockAt Pr s x y)
  | _ => 0

variable (q) in
/-- The genuine cap on colours. -/
def gDelta : List (Fin q) → List (Fin q) → L.K := fun _ inp =>
  match inp with
  | [x, y] => if x = y then 1 else 0
  | _ => 0

/-- The value of the cap system, on functions of colours. -/
def capEval : List (LegLabel N) → List ℕ → (List (Fin q) → L.K) → L.K
  | _, [], F => F []
  | bs, i :: rest, F =>
      if CapAt bs i then
        capEval (bs.take i ++ bs.drop (i + 2)) rest (insertValue i 2 0 (gDelta (L := L) q) F)
      else capEval bs rest F

/-- The genuine caps of the legs are the colour pairings. -/
theorem cap_colours {root : L.K} (TL : T.Laws root) (ℓ : LegLabel N)
    (hu : ∀ c ∈ [R.dual (T.letter ℓ), T.letter ℓ], R.letterDim c = q) (yv : WordIdx R.letterDim [])
    (z : WordIdx R.letterDim [R.dual (T.letter ℓ), T.letter ℓ]) :
    R.cap (T.letter ℓ) yv z = gDelta (L := L) q [] (colours _ hu z) := by
  obtain ⟨x, y, ⟨⟩⟩ := z
  cases yv
  exact (TL.cap ℓ.1 ℓ.2 x y).trans rfl

/-- The value of a tree state closed by its cap system is the cap evaluation of the represented
function. -/
theorem value_capSys {root : L.K} (TL : T.Laws root) : ∀ (pos : List ℕ) (bs : List (LegLabel N))
    (t : Expr R.signature [] (T.legs (bs.map relabel))) (F : List (Fin q) → L.K)
    (c : Expr R.signature (T.legs (bs.map relabel)) []), Represents R.signatureMat t F →
    T.capSys bs pos = some c →
    Expr.value R.letterDim R.signatureMat (Expr.comp t c) () () = capEval bs pos F
  | [], bs, t, F, c, ht, hc => by
    unfold capSys at hc
    split_ifs at hc with hb
    cases hc
    subst hb
    rw [capEval, value_comp_recastDom]
    have := ht (T.legs_dim []) ()
    exact (value_comp_id_nil R.signatureMat _).trans this
  | i :: rest, bs, t, F, c, ht, hc => by
    unfold capSys at hc
    unfold capEval
    by_cases h : CapAt bs i
    · rw [dite_of_pos h] at hc
      rw [ite_of_pos h]
      obtain ⟨c', hc', rfl⟩ := Option.map_eq_some_iff.mp hc
      rw [value_comp_recastDom, value_comp_comp, value_comp_recastDom]
      have hu : ∀ b ∈ R.signature.input (R.capSig (T.capLetter (shoreAt bs i))), R.letterDim b = q := by
        rw [T.capLetter_legs]
        exact T.legs_dim _
      have hg : GivenBy R.signatureMat (capAt (R.capSig (T.capLetter (shoreAt bs i))) (R.capSig_output _))
          (gDelta (L := L) q) :=
        givenBy_capAt _ _ _ (R.givenBy_capSig _ _ (T.cap_colours TL _))
      have hl := represents_insert R.signatureMat (l := T.legs ((bs.take i).map relabel))
        (r := T.legs ((bs.drop (i + 2)).map relabel)) hu _ F
        (represents_recast _ (by
          rw [T.capLetter_legs, ← T.legs_relabel_split (show bs[i]? = some (legLabel N (shoreAt bs i)) ∧
            bs[i + 1]? = some (legLabel N (!shoreAt bs i)) from h)]) ht) _ _ hg
      have e1 : (T.legs ((bs.take i).map relabel)).length = i := by
        simp [legs]
        exact (List.getElem?_eq_some_iff.mp h.1).1.le
      have e2 : (R.signature.input (R.capSig (T.capLetter (shoreAt bs i)))).length = 2 := by
        rw [R.capSig_input]
        rfl
      rw [e1, e2] at hl
      exact value_capSys TL rest _ _ _ c' (represents_recast _ _ hl) hc'
    · rw [dite_of_neg h] at hc
      rw [ite_of_neg h]
      exact value_capSys TL rest bs t F c ht hc

end ExpansionTable

end SymPlGH.Evaluation.Odd.Record
