module

public import SymPlGH.Decision.Loops.Cut.OddGradedParts
public import SymPlGH.Decision.Spaces.Graded.Realization

/-!
# The graded realization at a sum of simple units of the odd data (Section 44)

Theorem 44.4 (bounded objects for the string calculation, and the finite tests), and
Section 44 (the graded test is used over the resulting sum of corners), in the symmetric ranges of the natural
category
of the sum of an orthogonal family of simple units, one unit `o_{a c}` for each component `c`.

* `sumFac`, `letDimS`, `strDimS`, `ruleDimS`, `inDimS`, `oddDmS`, `oddNS`: the bounds at the sum, primitive
  recursive;
* `oddGradedRealizationSumAt`, `oddGradedRealizationSum`: **the graded realization at the sum** with the bounds
  `oddNS`, `oddW`, `oddWo`, `oddDmS`: the cyclic factors of the corners concatenated (`sumFac`); each grading letter
  the strand of its cut path in its corner, extended by the unit in the other corners and in the complement of the
  sum (`extPair`), so that its cup has Gram `λ`; its wraps, the objects `u v̄` of the rules and `Z v̄` of the input
  letters presented by the words of the alphabet of the sum from the chain rows of their parts at the corners
  (`SumParts.rowIso`); all memberships from the bounded expressions `GenAll` of all maps at the alphabet of the sum;
  there are no bridges; the strings of the input letters are the normal strings of the grades of their components at
  the counts of the labels of their paths.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Loops.Cut

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.IdempotentCompletion
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Graded SymPlGH.Decision.Compile.Bal SymPlGH.Evaluation.Odd.Chains
open SymPlGH.Decision.Bounded SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Evaluation.Odd.Fine
open SymPlGH.Tensor.Symmetry
open scoped Matrix

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] Corner.monoidal

universe u v u' v'

/-! ### The bounds at the sum -/

/-- **The factors of a family of corners**: the factor lists of the corners, concatenated in the order of
`cornerEnum`. -/
def sumFac {ι : Type} [Fintype ι] (fac : ι → List ℕ) : List ℕ :=
  (List.finRange (Fintype.card ι)).flatMap fun j => fac (cornerEnum ι j)

/-- The realized size of a grading letter extended by the unit of the other corners and of the complement of the
sum, and of its conjugate. -/
def letDimS (k ℓ p kr : ℕ) : ℕ := letDim k ℓ p kr + kr

/-- The realized size of the strand of a string of at most `n` extended letters, and of its conjugate. -/
def strDimS (k ℓ p kr n : ℕ) : ℕ := max 1 (letDimS k ℓ p kr) ^ n * kr

/-- The realized size of the objects `u v̄` of the rules at the sum. -/
def ruleDimS (k ℓ p kr : ℕ) : ℕ := strDimS k ℓ p kr (ruleLen k ℓ) * strDimS k ℓ p kr (ruleLen k ℓ)

/-- The realized size of the objects `Z v̄` of the input letters at the sum. -/
def inDimS (k ℓ p kr : ℕ) : ℕ := max 1 p ^ (2 * k + 1) * kr * strDimS k ℓ p kr (inStrLen k ℓ)

/-- The realized sizes of the objects named by outer codes at the sum. -/
def oddDmS (k ℓ p kr : ℕ) : ℕ := max (letDimS k ℓ p kr) (max (ruleDimS k ℓ p kr) (inDimS k ℓ p kr))

/-- The number of input letters and of the summands of every presentation at the sum, at least one: a zero object is
presented with one summand. -/
def oddNS (nI nΓ k ℓ a p kr c : ℕ) : ℕ :=
  max 1 (max nI (max (wrapCount (alphSize nΓ) (2 * loopLen k ℓ + a) c kr (letDimS k ℓ p kr))
    (max (presCount nΓ (ruleCL k ℓ) c kr (ruleDimS k ℓ p kr)) (presCount nΓ (inCL k ℓ) c kr (inDimS k ℓ p kr)))))

section Primrec

open SymPlGH.Algorithm

variable {α : Type} [Primcodable α] {f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈ : α → ℕ}

/-- `letDimS` is primitive recursive in its arguments. -/
theorem letDimS_primrec' (h₁ : Primrec f₁) (h₂ : Primrec f₂) (h₃ : Primrec f₃) (h₄ : Primrec f₄) :
    Primrec fun a => letDimS (f₁ a) (f₂ a) (f₃ a) (f₄ a) := by
  unfold letDimS
  exact Primrec.nat_add.comp (letDim_primrec' h₁ h₂ h₃ h₄) h₄

/-- `strDimS` is primitive recursive in its arguments. -/
theorem strDimS_primrec' (h₁ : Primrec f₁) (h₂ : Primrec f₂) (h₃ : Primrec f₃) (h₄ : Primrec f₄)
    (h₅ : Primrec f₅) : Primrec fun a => strDimS (f₁ a) (f₂ a) (f₃ a) (f₄ a) (f₅ a) := by
  unfold strDimS
  exact Primrec.nat_mul.comp (primrec₂_natPow.comp (Primrec.nat_max.comp (Primrec.const 1)
    (letDimS_primrec' h₁ h₂ h₃ h₄)) h₅) h₄

/-- `ruleDimS` is primitive recursive in its arguments. -/
theorem ruleDimS_primrec' (h₁ : Primrec f₁) (h₂ : Primrec f₂) (h₃ : Primrec f₃) (h₄ : Primrec f₄) :
    Primrec fun a => ruleDimS (f₁ a) (f₂ a) (f₃ a) (f₄ a) := by
  unfold ruleDimS
  have h := strDimS_primrec' h₁ h₂ h₃ h₄ (ruleLen_primrec' h₁ h₂)
  exact Primrec.nat_mul.comp h h

/-- `inDimS` is primitive recursive in its arguments. -/
theorem inDimS_primrec' (h₁ : Primrec f₁) (h₂ : Primrec f₂) (h₃ : Primrec f₃) (h₄ : Primrec f₄) :
    Primrec fun a => inDimS (f₁ a) (f₂ a) (f₃ a) (f₄ a) := by
  unfold inDimS
  exact Primrec.nat_mul.comp (Primrec.nat_mul.comp (primrec₂_natPow.comp (Primrec.nat_max.comp (Primrec.const 1) h₃)
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) h₁) (Primrec.const 1))) h₄)
    (strDimS_primrec' h₁ h₂ h₃ h₄ (inStrLen_primrec' h₁ h₂))

/-- `oddDmS` is primitive recursive in its arguments. -/
theorem oddDmS_primrec' (h₁ : Primrec f₁) (h₂ : Primrec f₂) (h₃ : Primrec f₃) (h₄ : Primrec f₄) :
    Primrec fun a => oddDmS (f₁ a) (f₂ a) (f₃ a) (f₄ a) := by
  unfold oddDmS
  exact Primrec.nat_max.comp (letDimS_primrec' h₁ h₂ h₃ h₄)
    (Primrec.nat_max.comp (ruleDimS_primrec' h₁ h₂ h₃ h₄) (inDimS_primrec' h₁ h₂ h₃ h₄))

/-- `oddNS` is primitive recursive in its arguments. -/
theorem oddNS_primrec' (h₁ : Primrec f₁) (h₂ : Primrec f₂) (h₃ : Primrec f₃) (h₄ : Primrec f₄)
    (h₅ : Primrec f₅) (h₆ : Primrec f₆) (h₇ : Primrec f₇) (h₈ : Primrec f₈) :
    Primrec fun a => oddNS (f₁ a) (f₂ a) (f₃ a) (f₄ a) (f₅ a) (f₆ a) (f₇ a) (f₈ a) := by
  unfold oddNS
  exact Primrec.nat_max.comp (Primrec.const 1) (Primrec.nat_max.comp h₁ (Primrec.nat_max.comp
    (wrapCount_primrec' (alphSize_primrec' h₂)
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) (loopLen_primrec' h₃ h₄)) h₅)
      h₈ h₇ (letDimS_primrec' h₃ h₄ h₆ h₇))
    (Primrec.nat_max.comp (presCount_primrec' h₂ (ruleCL_primrec' h₃ h₄) h₈ h₇ (ruleDimS_primrec' h₃ h₄ h₆ h₇))
      (presCount_primrec' h₂ (inCL_primrec' h₃ h₄) h₈ h₇ (inDimS_primrec' h₃ h₄ h₆ h₇)))))

end Primrec

/-! ### Counting the summands -/

/-- The wrap count is monotone in its first, second and last arguments. -/
theorem wrapCount_mono {nA nA' L L' c k D D' : ℕ} (hA : nA ≤ nA') (hL : L ≤ L') (hD : D ≤ D') :
    wrapCount nA L c k D ≤ wrapCount nA' L' c k D' := by
  unfold wrapCount
  have h1 : ∑ n ∈ Finset.range (L + 2), nA ^ n ≤ ∑ n ∈ Finset.range (L' + 2), nA' ^ n :=
    (Finset.sum_le_sum fun n _ => Nat.pow_le_pow_left hA n).trans (Finset.sum_le_sum_of_subset (by
      intro x hx
      simp only [Finset.mem_range] at hx ⊢
      omega))
  have h2 : max 1 c ^ (L + 1) ≤ max 1 c ^ (L' + 1) := Nat.pow_le_pow_right (le_max_left 1 c) (by omega)
  exact Nat.mul_le_mul h1 (Nat.mul_le_mul (Nat.mul_le_mul_right _ h2)
    (Nat.mul_le_mul hD (Nat.mul_le_mul_left _ hD)))

/-- The summand bound of a presentation of a chain row of length `L` by words over an alphabet of at most
`alphSize nΓ` letters is at most `presCount`. -/
theorem le_presCount {nA nΓ L c kr D Dx : ℕ} (hA : nA ≤ alphSize nΓ) (hD : D ≤ Dx) :
    (∑ n ∈ Finset.range (L + 1 + 1), nA ^ n) * ((max 1 c ^ (L + 1) * kr) * D) ≤ presCount nΓ L c kr Dx :=
  Nat.mul_le_mul (Finset.sum_le_sum fun n _ => Nat.pow_le_pow_left hA n) (Nat.mul_le_mul_left _ hD)

/-- **The alphabet has at most `alphSize |Γ|` letters** when it has at most `2^{|Γ|+1}` remainders. -/
theorem card_alphabet_le {κ : Type} [Fintype κ] {nΓ : ℕ} (hκ : Fintype.card κ ≤ 2 ^ (nΓ + 1)) :
    Fintype.card (Bool ⊕ κ) ≤ alphSize nΓ := by
  rw [Fintype.card_sum, Fintype.card_bool]
  unfold alphSize
  omega


/-! ### The graded realization at the sum -/

section RealizationAux

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {g : LoopGraph} (Od : OddDetectorData d)
  {m : ℕ} {oN : Fin m → (𝟙_ (NaturalCat Od.Xs) ⟶ 𝟙_ (NaturalCat Od.Xs))}
  {o_proj : ∀ i, UnitProj (naturalDagger Od.Xs) (oN i)} {o_orth : ∀ i j, i ≠ j → oN i ≫ oN j = 0}
  {o_sum : ∑ i, oN i = 𝟙 _} {cls : Fin m → Fin g.nv} {z : g.Pos → (𝟙_ (NaturalCat Od.Xs) ⟶ 𝟙_ _)}
  {z_proj : ∀ c, UnitProj (naturalDagger Od.Xs) (z c)} {o_le : ∀ i, oN i ≫ z (g.part (cls i)) = oN i}
  {U : Bool → NaturalCat Od.Xs} {k ℓ : ℕ}
  (F : CutFacts (oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U) k ℓ)
  (sums : HasOrthSums (naturalDagger Od.Xs))
  {κ : Type} [Fintype κ] [DecidableEq κ] {Zc : Od.Γ → TargetRanges (tcDagger Od.Xs Od.gens)}
  (hPD : PairData (DaggerKaroubi.monoidalDagger (tcDagger Od.Xs Od.gens)) (tcChain Od) Zc)
  {ι : Type} [Fintype ι] (a : ι → Fin m) [∀ c, Fact (UnitProj (naturalDagger Od.Xs) (oN (a c)))]
  (horthι : ∀ c c', c ≠ c' → oN (a c) ≫ oN (a c') = 0)
  (Dc : ∀ c, Bool → TargetRanges (Corner.dagger (d := tcDagger Od.Xs Od.gens) (o := tcUnit (oN (a c)))))
  (Rc : ∀ c, κ → TargetRanges (Corner.dagger (d := tcDagger Od.Xs Od.gens) (o := tcUnit (oN (a c)))))
  (eN : 𝟙_ (NaturalCat Od.Xs) ⟶ 𝟙_ (NaturalCat Od.Xs))
  (Ds : Bool → TargetRanges (symDagger (naturalDagger Od.Xs) eN))
  (Rs : κ → TargetRanges (symDagger (naturalDagger Od.Xs) eN))
  (Gs : ∀ X Y : Word (Bool ⊕ κ), Set (real (gl Rs Ds) X ⟶ real (gl Rs Ds) Y))
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {Fr : RefFrobenius K} (Gn : BimFunctor (naturalDagger Od.Xs) Fr)

include F sums hPD horthι in
/-- **The graded realization at the sum of an orthogonal family of simple units**, at any unit endomorphism `e_N` equal
to the sum of the units (Section 44 and Theorem 44.4):
the cyclic factors of the loop groups at the classes of the units `o_{a c}`, concatenated (`sumFac`); the grading
letters of the cut paths of their generator loops at `o_{a c}`, each extended by the unit of the other corners and of
the complement of the sum (`extPair`), so that its cup has `d d* = λ`, with presented wraps in the alphabet of the
sum; the rules of the nested cups with `B_r = u v̄` presented in the alphabet of the sum; the input letters `L(X)` of
the token paths `Xz y` at `o_{a (cJ y)}` with `A_Z = Z v̄`; all memberships with expressions of at most `E₀`
constructors from the bounded expressions `GenAll` of all maps at the alphabet of the sum, and the bounds `oddNS`,
`oddW`, `oddWo`, `oddDmS` under the restriction of a realization `Gn` of the natural category to the symmetric ranges
of the sum; there are no bridges. The string `v` of an input letter is the normal string of the grade `G c` of its
component at the count, in a spanning tree `T c` at the class of `o_{a c}`, of the label of its path; `G c` vanishes
modulo the orders on the lattice of the relators of `T c` and is additive modulo the orders. Every presented object
has a summand (`Pres.pad`: a zero object is presented by the zero map into the empty word). -/
theorem oddGradedRealizationSumAt
    (heo : eN = oSum fun c => oN (a c))
    (hjι : ∀ c (X : TargetRanges (naturalDagger Od.Xs)), Absorbs (naturalDagger Od.Xs) (oN (a c)) X →
      SymRange (naturalDagger Od.Xs) eN X)
    (LL : LoopLetterFacts (oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U) k)
    (hc : g.Checks) (hk : g.nv ≤ k) (hℓ : ∀ r ∈ g.rels, r.length ≤ ℓ)
    {a' : ℕ} (hAlpha : ∀ c, AlphabetCL Od (tcUnit (oN (a c))) (Dc c) (Rc c) a')
    (hN : ∀ c, NormalColumns Od (tcUnit (oN (a c))) (Rc c) (Dc c) Zc)
    (hκ : Fintype.card κ ≤ 2 ^ (Fintype.card Od.Γ + 1))
    (OD : ∀ b, OrthDecomp (DaggerKaroubi.monoidalDagger (symDagger (naturalDagger Od.Xs)
      eN)) (Ds b) (Fintype.card ι)
      fun j => flatSAt (o := fun c => oN (a c)) eN
        hjι (cornerEnum ι j) (aD Od (a (cornerEnum ι j)) (Dc (cornerEnum ι j)) b))
    (OR : ∀ x, OrthDecomp (DaggerKaroubi.monoidalDagger (symDagger (naturalDagger Od.Xs)
      eN)) (Rs x) (Fintype.card ι)
      fun j => flatSAt (o := fun c => oN (a c)) eN
        hjι (cornerEnum ι j) (aR Od (a (cornerEnum ι j)) (Rc (cornerEnum ι j)) x))
    {E₀ d₀ mg : ℕ}
    (hall : GenAll (DaggerKaroubi.monoidalDagger (symDagger (naturalDagger Od.Xs)
      eN)) Rs Ds Gs E₀ d₀)
    (hG : ∀ X Y, ∀ f ∈ Gs X Y, wleaves X + wleaves Y ≤ mg) (hd : oddD0 k ℓ a' mg ≤ d₀)
    {J : Type} [Fintype J] {nI : ℕ} (hJ : Fintype.card J ≤ nI) (cJ : J → ι) (Xz : J → List (Tok m Od.Γ))
    (hXz : ∀ y, (oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).FitsFrom (a (cJ y)) (a (cJ y)) (Xz y))
    (hXzl : ∀ y, (Xz y).length ≤ 2 * k + 1)
    {p kr c : ℕ} (hU : ∀ u, Fintype.card (Gn.obj (U u)).bim.ι ≤ p)
    (hC : ∀ q, Fintype.card (Gn.obj (Od.chainTc q).obj.obj).bim.ι ≤ p) (hkr : Fr.k ≤ kr)
    (hcc : ∀ l, Fintype.card ((Gn.ranges.restrictFull (SymRange (naturalDagger Od.Xs)
      eN)).ranges.obj (gl Rs Ds l)).bim.ι ≤ c) :
    ∃ fac : ι → List ℕ, (∀ c, (fac c).length ≤ k ^ 2) ∧ (∀ c, ∀ f ∈ fac c, f ≤ LoopGraph.facBound k ℓ) ∧
      ∃ GR : GradedRealization (DaggerKaroubi.monoidalDagger (symDagger (naturalDagger Od.Xs)
          eN)) Rs Ds Gs
          (Gn.ranges.restrictFull (SymRange (naturalDagger Od.Xs)
            eN)).ranges
          (sumFac fac) (oddNS nI (Fintype.card Od.Γ) k ℓ a' p kr c) (oddW k ℓ a') (oddWo k ℓ) E₀
          (oddDmS k ℓ p kr),
        GR.brg = none ∧ (∀ x, Nonempty (GR.gc.ltr x).W.unit.ι) ∧ (∀ x l, Nonempty ((GR.gc.ltr x).W.letter l).ι) ∧
          (∀ r h, Nonempty (GR.gc.Rs.B r h).ι) ∧ (∀ z', Nonempty (GR.inp.A z').ι) ∧
          ∃ e : GR.inp.ι ≃ J, (∀ z', GR.inp.Z z' =
          flatSAt (o := fun c => oN (a c)) eN hjι (cJ (e z')) (incl (Corner.dagger (d := naturalDagger Od.Xs)
            (o := oN (a (cJ (e z'))))) ((oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).inCorner
              (a (cJ (e z'))) (Xz (e z')) (hXz (e z')))) ∧ (GR.inp.v z').length ≤ inStrLen k ℓ) ∧
          ∃ (T : ∀ c : ι, LoopGraph.SpanTree g (cls (a c)))
            (G : ι → (Fin g.nv × g.Pos → ℤ) → Fin GR.gc.Φ.n → ℤ),
            (∀ c v, (T c).InL v → ∀ i, G c v i % (GR.gc.Φ.ord i : ℤ) = 0) ∧
            (∀ c v v' i, (G c (fun x => v x + v' x) i - (G c v i + G c v' i)) % (GR.gc.Φ.ord i : ℤ) = 0) ∧
            ∀ z', GR.inp.v z' = normStr GR.gc.Φ (G (cJ (e z')) ((T (cJ (e z'))).cnt
              (edgeStr (oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).lab (Xz (e z'))))) := by
  classical
  -- the parts of `d₀`
  simp only [oddD0, max_le_iff] at hd
  have hd1 := hd.1
  have hd2 := hd.2.1
  have hd3 := hd.2.2.1
  have hd4 := hd.2.2.2.1
  have hd5 := hd.2.2.2.2
  clear hd
  let S := oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U
  -- the corners, enumerated
  have he : eN = ∑ j, oN (a (cornerEnum ι j)) := by
    rw [heo, oSum]
    exact (Fintype.sum_equiv (cornerEnum ι) (fun j => oN (a (cornerEnum ι j))) (fun c => oN (a c))
      fun _ => rfl).symm
  have horth : ∀ j j' : Fin (Fintype.card ι), j ≠ j' →
      oN (a (cornerEnum ι j)) ≫ oN (a (cornerEnum ι j')) = 0 :=
    fun j j' hjj => horthι _ _ ((cornerEnum ι).injective.ne hjj)
  have hUe : Fact (UnitProj (naturalDagger Od.Xs) eN) :=
    ⟨by rw [heo]; exact unitProj_oSum (fun c => Fact.out) horthι⟩
  have hj : ∀ j (X : TargetRanges (naturalDagger Od.Xs)), Absorbs (naturalDagger Od.Xs) (oN (a (cornerEnum ι j))) X →
      SymRange (naturalDagger Od.Xs) eN X :=
    fun j => hjι (cornerEnum ι j)
  -- the loop factors and the cut paths of the grading letters of every corner
  have HF := fun j : Fin (Fintype.card ι) =>
    LoopGraph.exists_loopFactors_grade hc (cls (a (cornerEnum ι j))) hk hℓ
  choose fac gens normal hfl hfb hgl hgen hsingle hadd htriv hbound hne hnb Tr gm hgm hgmL hgmA using HF
  have hgenP : ∀ j, ∀ v ∈ gens j, g.Path (cls (a (cornerEnum ι j))) (cls (a (cornerEnum ι j))) v :=
    fun j v hv => (hgen j v hv).1
  have hgenL : ∀ j, ∀ v ∈ gens j, v.length ≤ LoopGraph.genBound k ℓ := fun j v hv => (hgen j v hv).2
  have HP := fun j : Fin (Fintype.card ι) => exists_loopPaths Od (a (cornerEnum ι j)) LL
    (n := (fac j).length) (gens j) (hgenL j)
    (fun x => ⟨LoopGraph.ewL_ne_nil (hadd j) (hsingle j) (hne j) x, LoopGraph.path_ewL (hgenP j) x⟩)
  choose Xp hXp hXe hXl hPc using HP
  have hXp0 : ∀ j x, Xp j x ≠ [] := fun j x h =>
    LoopGraph.ewL_ne_nil (hadd j) (hsingle j) (hne j) x (by rw [← hXe j x, h]; rfl)
  -- the cups of the grading letters of the corners
  have Pc : ∀ j x, S.PathCups (a (cornerEnum ι j)) (Xp j x) := fun j x => (hPc j x).some
  -- the realization of the symmetric ranges of the sum and the hom spaces
  have hfin : ∀ A B : TargetRanges (symDagger (naturalDagger Od.Xs) eN), FiniteDimensional ℂ (A ⟶ B) :=
    finiteDimensional_hom_of_bim (Gn.ranges.restrictFull (SymRange (naturalDagger Od.Xs) eN)).ranges
  have hTw : ∀ L, 2 * (L + 2) ≤ d₀ → ∀ P ∈ listWords (τ := Bool ⊕ κ) (L + 1),
      ∀ Q ∈ listWords (τ := Bool ⊕ κ) (L + 1), ∀ f : real (gl Rs Ds) P ⟶ real (gl Rs Ds) Q,
        f ∈ (genWordCat (DaggerKaroubi.monoidalDagger (symDagger (naturalDagger Od.Xs) eN)) Gs).S P Q :=
    fun L hL P hP Q hQ f => (hall P Q (by
      have := wleaves_of_mem_listWords hP
      have := wleaves_of_mem_listWords hQ
      omega) f).generated
  -- presentations from chain rows of the parts
  have presOf : ∀ (X : TargetRanges (symDagger (naturalDagger Od.Xs) eN)) (Sp : SumParts eN hj X) (L : ℕ),
      2 * (L + 2) ≤ d₀ → (∀ j, ChainRow Od (a (cornerEnum ι j)) (Sp.P j) L) →
      ∃ pr : Pres (genWordCat (DaggerKaroubi.monoidalDagger (symDagger (naturalDagger Od.Xs) eN)) Gs) X,
        Fintype.card pr.ι ≤ max 1 (∑ P ∈ listWords (τ := Bool ⊕ κ) (L + 1),
          Module.finrank ℂ (X ⟶ real (gl Rs Ds) P)) ∧ (∀ i, wleaves (pr.P i) ≤ L + 2) ∧ Nonempty pr.ι := by
    intro X Sp L hL hrow
    choose ls hls hR using fun j => ChainRow.toWords hPD (hN (cornerEnum ι j)) (hrow j)
    refine RowIso.exists_pres_words_pad _ (hTw L hL) ?_ (SumParts.rowIso OR OD he Sp hR)
    intro l hl
    rcases List.mem_append.1 hl with hl | hl
    · obtain ⟨j, -, hj'⟩ := List.mem_flatMap.1 hl
      exact hls j l hj'
    · rw [List.mem_singleton] at hl
      rw [hl]
      exact Nat.zero_le _
  -- the presented wraps of the extended grading letters
  have hwL : 2 * (2 * loopLen k ℓ + a' + 2) ≤ d₀ := by unfold wrapLen at hd1; omega
  have hpU : ∀ x : GLetter (sumΦ fac hne).n,
      ∃ pr : Pres (genWordCat (DaggerKaroubi.monoidalDagger (symDagger (naturalDagger Od.Xs) eN)) Gs)
        (sL fac hne Xp hXp hXp0 Pc eN hj sums x ⊗ (𝟙_ _ ⊗ sbL fac hne Xp hXp hXp0 Pc eN hj sums x)),
        Fintype.card pr.ι ≤ max 1 (∑ P ∈ listWords (τ := Bool ⊕ κ) (2 * loopLen k ℓ + a' + 1),
          Module.finrank ℂ ((sL fac hne Xp hXp hXp0 Pc eN hj sums x ⊗
            (𝟙_ _ ⊗ sbL fac hne Xp hXp hXp0 Pc eN hj sums x)) ⟶ real (gl Rs Ds) P)) ∧
        (∀ i, wleaves (pr.P i) ≤ 2 * loopLen k ℓ + a' + 2) ∧ Nonempty pr.ι := by
    intro x
    refine presOf _ ((partsL fac hne Xp hXp hXp0 Pc eN hj horth he sums x).tensor horth he
      ((SumParts.unit eN hj).tensor horth he (partsLb fac hne Xp hXp hXp0 Pc eN hj horth he sums x))) _ hwL
      fun cc => ?_
    change ChainRow Od (a (cornerEnum ι cc)) ((partsL fac hne Xp hXp hXp0 Pc eN hj horth he sums x).P cc ⊗
      (𝟙_ _ ⊗ (partsLb fac hne Xp hXp hXp0 Pc eN hj horth he sums x).P cc)) _
    simp only [partsL_P, partsLb_P]
    exact ChainRow.mono Od _ (chainRow_wrapL Od F sums hXl x cc (chainRow_unit Od (a (cornerEnum ι cc))))
      (by omega)
  have hpL : ∀ (x : GLetter (sumΦ fac hne).n) (l : Bool ⊕ κ),
      ∃ pr : Pres (genWordCat (DaggerKaroubi.monoidalDagger (symDagger (naturalDagger Od.Xs) eN)) Gs)
        (sL fac hne Xp hXp hXp0 Pc eN hj sums x ⊗ (gl Rs Ds l ⊗ sbL fac hne Xp hXp hXp0 Pc eN hj sums x)),
        Fintype.card pr.ι ≤ max 1 (∑ P ∈ listWords (τ := Bool ⊕ κ) (2 * loopLen k ℓ + a' + 1),
          Module.finrank ℂ ((sL fac hne Xp hXp hXp0 Pc eN hj sums x ⊗
            (gl Rs Ds l ⊗ sbL fac hne Xp hXp hXp0 Pc eN hj sums x)) ⟶ real (gl Rs Ds) P)) ∧
        (∀ i, wleaves (pr.P i) ≤ 2 * loopLen k ℓ + a' + 2) ∧ Nonempty pr.ι := by
    intro x l
    rcases l with b | x'
    · refine presOf _ ((partsL fac hne Xp hXp hXp0 Pc eN hj horth he sums x).tensor horth he
        ((SumParts.ofDecomp (Y := fun j => aD Od (a (cornerEnum ι j)) (Dc (cornerEnum ι j)) b) horth he
          (OD b)).tensor horth he (partsLb fac hne Xp hXp hXp0 Pc eN hj horth he sums x))) _ hwL fun cc => ?_
      change ChainRow Od (a (cornerEnum ι cc)) ((partsL fac hne Xp hXp hXp0 Pc eN hj horth he sums x).P cc ⊗
        (aD Od (a (cornerEnum ι cc)) (Dc (cornerEnum ι cc)) b ⊗
          (partsLb fac hne Xp hXp hXp0 Pc eN hj horth he sums x).P cc)) _
      simp only [partsL_P, partsLb_P]
      exact chainRow_wrapL Od F sums hXl x cc (chainRow_move Od (a (cornerEnum ι cc)) ((hAlpha _).1 b))
    · refine presOf _ ((partsL fac hne Xp hXp hXp0 Pc eN hj horth he sums x).tensor horth he
        ((SumParts.ofDecomp (Y := fun j => aR Od (a (cornerEnum ι j)) (Rc (cornerEnum ι j)) x') horth he
          (OR x')).tensor horth he (partsLb fac hne Xp hXp hXp0 Pc eN hj horth he sums x))) _ hwL fun cc => ?_
      change ChainRow Od (a (cornerEnum ι cc)) ((partsL fac hne Xp hXp hXp0 Pc eN hj horth he sums x).P cc ⊗
        (aR Od (a (cornerEnum ι cc)) (Rc (cornerEnum ι cc)) x' ⊗
          (partsLb fac hne Xp hXp hXp0 Pc eN hj horth he sums x).P cc)) _
      simp only [partsL_P, partsLb_P]
      exact chainRow_wrapL Od F sums hXl x cc (chainRow_move Od (a (cornerEnum ι cc)) ((hAlpha _).2 x'))
  choose pU hpUc hpUl hpUn using hpU
  choose pL hpLc hpLl hpLn using hpL
  -- the word lengths of the wraps
  have hw1 : 1 ≤ wrapLen k ℓ a' := by unfold wrapLen; omega
  have hw3 : 3 * (2 * loopLen k ℓ + a' + 2) ≤ d₀ := hd1
  have hw1' : 1 + (2 * loopLen k ℓ + a' + 2) ≤ d₀ := by unfold wrapLen at hd1; omega
  have hwg : (2 * loopLen k ℓ + a' + 2) * mg ≤ d₀ := hd2
  -- the lengths of the sides of the rules
  have hfbAll : ∀ f ∈ sumFall fac, f ≤ LoopGraph.facBound k ℓ := by
    intro f hf
    obtain ⟨j, -, hj'⟩ := List.mem_flatMap.1 hf
    exact hfb j f hj'
  have hnr : ∀ r : Rule (sumΦ fac hne).n, r.Legal (sumΦ fac hne) →
      (r.lhs (sumΦ fac hne)).length ≤ ruleLen k ℓ ∧ r.rhs.length ≤ ruleLen k ℓ := by
    intro r _
    unfold ruleLen
    cases r with
    | exch x y => simp [Rule.lhs, Rule.rhs]
    | cancel i s' => simp [Rule.lhs, Rule.rhs]
    | del i =>
      have := hfbAll _ (List.get_mem (sumFall fac) i)
      simp only [Rule.lhs, Rule.rhs, List.length_replicate, List.length_nil]
      constructor <;> omega
  -- the grades of the components and the strings of the input letters
  have hcl : ∀ c : ι, cls (a (cornerEnum ι ((cornerEnum ι).symm c))) = cls (a c) := fun c => by
    rw [Equiv.apply_symm_apply]
  have hTex : ∃ Tι : ∀ c : ι, LoopGraph.SpanTree g (cls (a c)), ∀ c,
      (Tι c).cnt = (Tr ((cornerEnum ι).symm c)).cnt ∧ (Tι c).InL = (Tr ((cornerEnum ι).symm c)).InL :=
    ⟨fun c => cast (congrArg (LoopGraph.SpanTree g) (hcl c)) (Tr ((cornerEnum ι).symm c)),
      fun c => spanTree_cast (hcl c) (Tr ((cornerEnum ι).symm c))⟩
  obtain ⟨Tι, hTι⟩ := hTex
  have hvex : ∃ vS : J → List (GLetter (sumΦ fac hne).n), ∀ y, vS y = normStr (sumΦ fac hne)
      (gradeS fac hne ((cornerEnum ι).symm (cJ y)) (gm ((cornerEnum ι).symm (cJ y)))
        ((Tι (cJ y)).cnt (edgeStr S.lab (Xz y)))) := ⟨_, fun _ => rfl⟩
  obtain ⟨vS, hvSd⟩ := hvex
  have hvS : ∀ y, (vS y).length ≤ inStrLen k ℓ := by
    intro y
    rw [hvSd]
    refine (length_normStr_gradeS fac hne _ _ _ (B := LoopGraph.normBound k ℓ * (2 * k + 2)) (fun t => ?_)
      (fun i => hfbAll _ (List.get_mem _ i))).trans ?_
    · rw [(hTι (cJ y)).1, ← hgm]
      refine (hnb _ _ t).trans ?_
      have hwl : (edgeStr S.lab (Xz y)).length ≤ 2 * k + 1 := (S.length_edgeStr_le (Xz y)).trans (hXzl y)
      push_cast
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : (edgeStr S.lab (Xz y)).length + 1 ≤ 2 * k + 2))
        (Nat.cast_nonneg _)
    · unfold inStrLen
      exact Nat.mul_le_mul_right _ (hfl _)
  have hexpS : ∀ y t, expoLo (hne ((cornerEnum ι).symm (cJ y))) (lkL fac hne ((cornerEnum ι).symm (cJ y))) (vS y) t ≡
      normal ((cornerEnum ι).symm (cJ y)) (edgeStr S.lab (Xz y)) t
        [ZMOD ((fac ((cornerEnum ι).symm (cJ y))).get t : ℤ)] := by
    intro y t
    rw [expoLo_lkL, hvSd, (hTι (cJ y)).1]
    have h1 := expo_normStr_modEq (Φ := sumΦ fac hne) (gradeS fac hne ((cornerEnum ι).symm (cJ y))
      (gm ((cornerEnum ι).symm (cJ y))) ((Tr ((cornerEnum ι).symm (cJ y))).cnt (edgeStr S.lab (Xz y))))
      (globL fac hne ((cornerEnum ι).symm (cJ y)) (t, true)).1
    rw [gradeS_globL, ord_globL, ← hgm] at h1
    exact h1
  -- the presented objects `Z v̄` of the input letters, from the chain row of their part at their corner
  have hdIn : 2 * (inCL k ℓ + 2) ≤ d₀ := by omega
  have presOf1 : ∀ (j : Fin (Fintype.card ι))
      (Z' : TargetRanges (Corner.dagger (d := naturalDagger Od.Xs) (o := oN (a (cornerEnum ι j)))))
      (V : TargetRanges (symDagger (naturalDagger Od.Xs) eN)) (Sp : SumParts eN hj V) (L : ℕ),
      2 * (L + 2) ≤ d₀ → ChainRow Od (a (cornerEnum ι j)) (Z' ⊗ Sp.P j) L →
      ∃ pr : Pres (genWordCat (DaggerKaroubi.monoidalDagger (symDagger (naturalDagger Od.Xs) eN)) Gs)
        (flatSAt eN hj j Z' ⊗ V),
        Fintype.card pr.ι ≤ max 1 (∑ P ∈ listWords (τ := Bool ⊕ κ) (L + 1),
          Module.finrank ℂ ((flatSAt eN hj j Z' ⊗ V) ⟶ real (gl Rs Ds) P)) ∧ (∀ i, wleaves (pr.P i) ≤ L + 2) ∧
        Nonempty pr.ι := by
    intro j Z' V Sp L hL hrow
    have hrw := ChainRow.toWords hPD (hN (cornerEnum ι j)) hrow
    obtain ⟨ls, hls, hR⟩ := hrw
    exact RowIso.exists_pres_words_pad _ (hTw L hL) hls (rowIso_whiskerLeft_part (h := hj) eN OR OD Z' Sp hR)
  -- the sizes
  have hpt : ∀ t, Fintype.card (Gn.obj (S.tobj t)).bim.ι ≤ p := by
    rintro (⟨i, u, j⟩ | ⟨i, q, j⟩)
    · exact hU u
    · exact hC q
  have hsL := fun x => card_sL_le fac hne Xp hXp hXp0 Pc eN hj horth he sums Gn hpt hkr hXl x
  -- the counts
  have hA : Fintype.card (Bool ⊕ κ) ≤ alphSize (Fintype.card Od.Γ) := card_alphabet_le hκ
  have hN1 : wrapCount (alphSize (Fintype.card Od.Γ)) (2 * loopLen k ℓ + a') c kr (letDimS k ℓ p kr) ≤
      oddNS nI (Fintype.card Od.Γ) k ℓ a' p kr c :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hN2 : presCount (Fintype.card Od.Γ) (ruleCL k ℓ) c kr (ruleDimS k ℓ p kr) ≤
      oddNS nI (Fintype.card Od.Γ) k ℓ a' p kr c :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hN3 : presCount (Fintype.card Od.Γ) (inCL k ℓ) c kr (inDimS k ℓ p kr) ≤
      oddNS nI (Fintype.card Od.Γ) k ℓ a' p kr c :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hN0 : 1 ≤ oddNS nI (Fintype.card Od.Γ) k ℓ a' p kr c := le_max_left _ _
  have hB1 : Fintype.card ((Gn.ranges.restrictFull (SymRange (naturalDagger Od.Xs) eN)).ranges.obj
      (𝟙_ _)).bim.ι ≤ max kr c := by
    rw [card_unit_obj_eq]
    exact hkr.trans (le_max_left _ _)
  have hW1 : wrapLen k ℓ a' ≤ oddW k ℓ a' := le_max_left _ _
  have hW2 : ruleCL k ℓ + 2 ≤ oddW k ℓ a' := (le_max_left _ _).trans (le_max_right _ _)
  have hW3 : inCL k ℓ + 2 ≤ oddW k ℓ a' := (le_max_right _ _).trans (le_max_right _ _)
  -- the input letters and their sizes
  let Zf : J → TargetRanges (symDagger (naturalDagger Od.Xs) eN) := fun y =>
    flatSAt (o := fun c => oN (a c)) eN hjι (cJ y) (incl (Corner.dagger (d := naturalDagger Od.Xs)
      (o := oN (a (cJ y)))) (S.inCorner (a (cJ y)) (Xz y) (hXz y)))
  have hZdim : ∀ y, Fintype.card ((Gn.ranges.restrictFull (SymRange (naturalDagger Od.Xs) eN)).ranges.obj
      (Zf y)).bim.ι ≤ max 1 p ^ (2 * k + 1) * kr := by
    intro y
    refine (card_ranges_le _ _).trans ?_
    change Fintype.card (Gn.ranges.obj (S.inCorner (a (cJ y)) (Xz y) (hXz y)).obj).bim.ι ≤ _
    have hiso := S.exists_iso_inCorner (a (cJ y)) (Xz y) (hXz y)
    obtain ⟨e', he'⟩ := hiso
    refine (card_le_of_isometry Gn.ranges e' he').trans ((card_path_le Gn _ hpt hkr _).trans ?_)
    exact Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left (le_max_right 1 p) _).trans
      (Nat.pow_le_pow_right (lt_of_lt_of_le Nat.one_pos (le_max_left 1 _)) (hXzl y)))
  -- the grading letters of the sum
  let ltrS : GLetter (sumΦ fac hne).n →
      GLetS (d := DaggerKaroubi.monoidalDagger (symDagger (naturalDagger Od.Xs) eN)) Gs := fun x =>
    GLetS.ofPair (pairL fac hne Xp hXp hXp0 Pc eN hj sums x) (lamL_pos fac hne Xp hXp hXp0 Pc x)
      (pairL_r_gram fac hne Xp hXp hXp0 Pc eN hj he sums x) ⟨pU x, pL x⟩ (hpUl x) (fun l => hpLl x l) hall
      hw3 hw1' hwg hG
  have hU' : ∀ x i, wleaves ((ltrS x).W.unit.P i) ≤ wrapLen k ℓ a' := fun x i => hpUl x i
  have hL' : ∀ x l i, wleaves (((ltrS x).W.letter l).P i) ≤ wrapLen k ℓ a' := fun x l i => hpLl x l i
  -- the rules: the strands of the two sides and the conjugate strand, with their parts
  have hpR : ∀ (r : Rule (sumΦ fac hne).n) (_ : r.Legal (sumΦ fac hne)),
      ∃ pr : Pres (genWordCat (DaggerKaroubi.monoidalDagger (symDagger (naturalDagger Od.Xs) eN)) Gs)
        ((strS ltrS (r.lhs (sumΦ fac hne))).V ⊗ (strS ltrS r.rhs).Vb),
        Fintype.card pr.ι ≤ max 1 (∑ P ∈ listWords (τ := Bool ⊕ κ) (ruleCL k ℓ + 1),
          Module.finrank ℂ (((strS ltrS (r.lhs (sumΦ fac hne))).V ⊗ (strS ltrS r.rhs).Vb) ⟶ real (gl Rs Ds) P)) ∧
        (∀ i, wleaves (pr.P i) ≤ ruleCL k ℓ + 2) ∧ Nonempty pr.ι := by
    intro r hr
    refine presOf _ ((SumParts.strandV horth he ltrS (fun x => partsL fac hne Xp hXp hXp0 Pc eN hj horth he sums x)
        (r.lhs (sumΦ fac hne))).tensor horth he
      (SumParts.strandVb horth he ltrS (fun x => partsLb fac hne Xp hXp hXp0 Pc eN hj horth he sums x) r.rhs)) _
      (by omega) fun cc => ?_
    change ChainRow Od (a (cornerEnum ι cc))
      ((SumParts.strandV horth he ltrS (fun x => partsL fac hne Xp hXp hXp0 Pc eN hj horth he sums x)
        (r.lhs (sumΦ fac hne))).P cc ⊗
      (SumParts.strandVb horth he ltrS (fun x => partsLb fac hne Xp hXp hXp0 Pc eN hj horth he sums x) r.rhs).P cc) _
    have e0 := SumParts.strandV_P horth he ltrS (fun x => partsL fac hne Xp hXp hXp0 Pc eN hj horth he sums x) cc
      (r.lhs (sumΦ fac hne))
    have e0' := SumParts.strandVb_P horth he ltrS (fun x => partsLb fac hne Xp hXp hXp0 Pc eN hj horth he sums x) cc
      r.rhs
    simp only [e0, e0', partsL_P, partsLb_P]
    refine chainRow_ruleL Od F sums hXl hgenP hadd htriv hsingle hbound hXe cc _ _ (fun t => ?_) ?_
    · rw [expoLo_lkL, expoLo_lkL]
      have := (sumΦ fac hne).rule_expo r hr (globL fac hne cc (t, true)).1
      rwa [ord_globL] at this
    · have h1 : (r.lhs (sumΦ fac hne)).length + r.rhs.length ≤ 4 + LoopGraph.facBound k ℓ :=
        LoopGraph.length_rule_le (sumFall_ne fac hne) hfbAll r
      unfold ruleLen
      omega
  choose pR hpRc hpRl hpRn using hpR
  let Rls := cupRules (Φ := sumΦ fac hne) ltrS pR
  have hB : ∀ r h i, wleaves ((Rls.B r h).P i) ≤ ruleCL k ℓ + 2 := fun r h i => hpRl r h i
  let gc : GradedChecks (d := DaggerKaroubi.monoidalDagger (symDagger (naturalDagger Od.Xs) eN)) Gs :=
    ⟨sumΦ fac hne, ltrS, Rls, nchecks_of_genAll hall hw1 hU' hL' Rls hB hd3 hnr,
      overlapTests_of_genAll hall hw1 hU' hL' Rls hB (fun r h => (hnr r h).1) hd4⟩
  have hpA : ∀ y : J, ∃ pr : Pres (genWordCat (DaggerKaroubi.monoidalDagger
      (symDagger (naturalDagger Od.Xs) eN)) Gs) (Zf y ⊗ (strS ltrS (vS y)).Vb),
      Fintype.card pr.ι ≤ max 1 (∑ P ∈ listWords (τ := Bool ⊕ κ) (inCL k ℓ + 1),
        Module.finrank ℂ ((Zf y ⊗ (strS ltrS (vS y)).Vb) ⟶ real (gl Rs Ds) P)) ∧
      (∀ i, wleaves (pr.P i) ≤ inCL k ℓ + 2) ∧ Nonempty pr.ι := by
    intro y
    have key : ∀ (c : ι) (hc : cornerEnum ι ((cornerEnum ι).symm (cJ y)) = c)
        (hX : S.FitsFrom (a c) (a c) (Xz y)),
        ∃ pr : Pres (genWordCat (DaggerKaroubi.monoidalDagger (symDagger (naturalDagger Od.Xs) eN)) Gs)
          (flatSAt (o := fun c => oN (a c)) eN hjι c (incl (Corner.dagger (d := naturalDagger Od.Xs)
            (o := oN (a c))) (S.inCorner (a c) (Xz y) hX)) ⊗ (strS ltrS (vS y)).Vb),
          Fintype.card pr.ι ≤ max 1 (∑ P ∈ listWords (τ := Bool ⊕ κ) (inCL k ℓ + 1),
            Module.finrank ℂ ((flatSAt (o := fun c => oN (a c)) eN hjι c (incl (Corner.dagger
              (d := naturalDagger Od.Xs) (o := oN (a c))) (S.inCorner (a c) (Xz y) hX)) ⊗
                (strS ltrS (vS y)).Vb) ⟶ real (gl Rs Ds) P)) ∧
          (∀ i, wleaves (pr.P i) ≤ inCL k ℓ + 2) ∧ Nonempty pr.ι := by
      intro c hc hX
      subst hc
      refine presOf1 ((cornerEnum ι).symm (cJ y)) (incl (Corner.dagger (d := naturalDagger Od.Xs)
        (o := oN (a (cornerEnum ι ((cornerEnum ι).symm (cJ y)))))) (S.inCorner _ (Xz y) hX)) _
        (SumParts.strandVb horth he ltrS (fun x => partsLb fac hne Xp hXp hXp0 Pc eN hj horth he sums x) (vS y))
        _ hdIn ?_
      have e0 := SumParts.strandVb_P horth he ltrS (fun x => partsLb fac hne Xp hXp hXp0 Pc eN hj horth he sums x)
        ((cornerEnum ι).symm (cJ y)) (vS y)
      simp only [e0, partsLb_P]
      exact chainRow_inputL Od F sums hXl hgenP hadd htriv hsingle hbound hXe _ (Xz y) hX (hXzl y) (vS y) (hvS y)
        (hexpS y)
    exact key (cJ y) (Equiv.apply_symm_apply _ _) (hXz y)
  choose pA hpAc hpAl hpAn using hpA
  have hvl : ∀ y, wrapLen k ℓ a' ^ (vS y).length ≤ wrapLen k ℓ a' ^ inStrLen k ℓ := fun y =>
    Nat.pow_le_pow_right hw1 (hvS y)
  let inp := cupInputs gc Zf vS (fun y => by rw [hvSd]; exact valid_normStr _) pA (fun y => (memN_of_genAll hall
    (hpAl y) (tensor_leaves (hpAl y) (pv_leaves hU' hL' _)) (by have := hvl y; omega) _).mem)
  have hsS : ∀ x, Fintype.card ((Gn.ranges.restrictFull (SymRange (naturalDagger Od.Xs) eN)).ranges.obj
      (ltrS x).g.s).bim.ι ≤ letDimS k ℓ p kr := fun x => (hsL x).1
  have hsbS : ∀ x, Fintype.card ((Gn.ranges.restrictFull (SymRange (naturalDagger Od.Xs) eN)).ranges.obj
      (ltrS x).g.sb).bim.ι ≤ letDimS k ℓ p kr := fun x => (hsL x).2
  have hstrV : ∀ u : List (GLetter (sumΦ fac hne).n), ∀ n, u.length ≤ n →
      Fintype.card ((Gn.ranges.restrictFull (SymRange (naturalDagger Od.Xs) eN)).ranges.obj
        (strS ltrS u).V).bim.ι ≤ strDimS k ℓ p kr n :=
    fun u n hu => (card_strandV_le _ hsS hkr u).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (lt_of_lt_of_le Nat.one_pos (le_max_left 1 _)) hu))
  have hstrVb : ∀ u : List (GLetter (sumΦ fac hne).n), ∀ n, u.length ≤ n →
      Fintype.card ((Gn.ranges.restrictFull (SymRange (naturalDagger Od.Xs) eN)).ranges.obj
        (strS ltrS u).Vb).bim.ι ≤ strDimS k ℓ p kr n :=
    fun u n hu => (card_strandVb_le _ hsbS hkr u).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (lt_of_lt_of_le Nat.one_pos (le_max_left 1 _)) hu))
  have hBdim : ∀ r h, Fintype.card ((Gn.ranges.restrictFull (SymRange (naturalDagger Od.Xs) eN)).ranges.obj
      (Rls.B r h).X).bim.ι ≤ ruleDimS k ℓ p kr :=
    fun r h => (card_tensor_obj_le _ _ _).trans (Nat.mul_le_mul (hstrV _ _ (hnr r h).1) (hstrVb _ _ (hnr r h).2))
  have hAdim : ∀ y, Fintype.card ((Gn.ranges.restrictFull (SymRange (naturalDagger Od.Xs) eN)).ranges.obj
      (inp.A y).X).bim.ι ≤ inDimS k ℓ p kr :=
    fun y => (card_tensor_obj_le _ _ _).trans (Nat.mul_le_mul (hZdim y) (hstrVb _ _ (hvS y)))
  have hwrapN : ∀ x (B : TargetRanges (symDagger (naturalDagger Od.Xs) eN)),
      Fintype.card ((Gn.ranges.restrictFull (SymRange (naturalDagger Od.Xs) eN)).ranges.obj B).bim.ι ≤ max kr c →
      ∑ P ∈ listWords (τ := Bool ⊕ κ) (2 * loopLen k ℓ + a' + 1), Module.finrank ℂ
        ((ltrS x).g.F B ⟶ real (gl Rs Ds) P) ≤ oddNS nI (Fintype.card Od.Γ) k ℓ a' p kr c :=
    fun x B hB => (sum_finrank_wrap_le _ Rs Ds (ltrS x).g B hcc hkr (hsS x) (hsbS x) hB).trans
      ((wrapCount_mono hA le_rfl le_rfl).trans hN1)
  refine ⟨fun c => fac ((cornerEnum ι).symm c), fun c => hfl _, fun c => hfb _,
    ⟨gc, inp, none, ?_, ‹Fintype J›, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_⟩, rfl, hpUn, hpLn, hpRn, hpAn, Equiv.refl J, fun y => ⟨rfl, hvS y⟩, Tι,
    fun c => gradeS fac hne ((cornerEnum ι).symm c) (gm ((cornerEnum ι).symm c)), fun c v hv i => ?_,
    fun c v v' i => ?_, fun y => hvSd y⟩
  · -- the factors
    refine (List.ofFn_get (sumFall fac)).trans ?_
    have e : (fun j => fac ((cornerEnum ι).symm (cornerEnum ι j))) = fac :=
      funext fun j => by rw [Equiv.symm_apply_apply]
    show sumFall fac = (List.finRange (Fintype.card ι)).flatMap fun j => fac ((cornerEnum ι).symm (cornerEnum ι j))
    rw [e]
  · -- the input letters
    exact hJ.trans ((le_max_left _ _).trans (le_max_right _ _))
  · -- no bridges
    intro br hbr
    cases hbr
  · -- the presented wraps
    intro x
    exact ⟨⟨(hpUc x).trans (max_le hN0 (hwrapN x _ hB1)), fun i => (hU' x i).trans hW1⟩,
      fun l => ⟨(hpLc x l).trans (max_le hN0 (hwrapN x _ ((hcc l).trans (le_max_right _ _)))),
        fun i => (hL' x l i).trans hW1⟩⟩
  · -- the objects of the rules
    intro r h
    refine ⟨(hpRc r h).trans (max_le hN0 ?_), fun i => (hB r h i).trans hW2⟩
    exact (sum_finrank_listWords_le _ Rs Ds _ hcc hkr (ruleCL k ℓ + 1)).trans
      ((le_presCount hA (hBdim r h)).trans hN2)
  · -- the objects of the input letters
    intro y
    refine ⟨(hpAc y).trans (max_le hN0 ?_), fun i => (hpAl y i).trans hW3⟩
    exact (sum_finrank_listWords_le _ Rs Ds _ hcc hkr (inCL k ℓ + 1)).trans
      ((le_presCount hA (hAdim y)).trans hN3)
  · -- the grading letters
    intro x
    exact ⟨(hsS x).trans (le_max_left _ _), (hsbS x).trans (le_max_left _ _)⟩
  · intro r h
    exact (hBdim r h).trans ((le_max_left _ _).trans (le_max_right _ _))
  · intro y
    exact (hAdim y).trans ((le_max_right _ _).trans (le_max_right _ _))
  · intro br hbr
    cases hbr
  · intro x
    exact memN_of_genAll hall (tensor_leaves (hU' x) (hU' x)) (hU' x) (by omega) _
  · intro x
    exact memN_of_genAll hall (tensor_leaves (hU' x) (hU' x)) (hU' x) (by omega) _
  · intro x l
    exact memN_of_genAll hall (tensor_leaves (hL' x l) (hU' x)) (hL' x l) (by omega) _
  · intro x l
    exact memN_of_genAll hall (tensor_leaves (hU' x) (hL' x l)) (hL' x l) (by omega) _
  · intro x X Y f hf
    exact memN_of_genAll hall (wp_leaves (ltrS x).W (ltrS x).hW (hU' x) (hL' x) X)
      (wp_leaves (ltrS x).W (ltrS x).hW (hU' x) (hL' x) Y)
      (by rw [← Nat.mul_add]; exact (Nat.mul_le_mul_left _ (hG X Y f hf)).trans hd2) _
  · intro x
    exact memN_of_genAll hall (a := 1) (fun _ => le_rfl)
      (wp_leaves (ltrS x).W (ltrS x).hW (hU' x) (hL' x) .empty) (by simp only [wleaves]; omega) _
  · intro x
    exact ⟨projN_of_genAll hall (hU' x) (by omega), fun l => projN_of_genAll hall (hL' x l) (by omega)⟩
  · intro r h
    exact projN_of_genAll hall (hB r h) (by omega)
  · intro y
    exact projN_of_genAll hall (hpAl y) (by omega)
  · intro r h
    exact nmem_of_genAll hall hw1 hU' hL' Rls hB hd3 r h (hnr r h).1 (hnr r h).2
  · intro w hw s₁ s₂ x H Jp _ hJp
    exact ovl_of_genAll hall hw1 hU' hL' Rls hB hd4 hw s₁ s₂ x H Jp hJp _
  · intro y
    have h2 : wrapLen k ℓ a' ^ (inp.v y).length ≤ wrapLen k ℓ a' ^ inStrLen k ℓ := hvl y
    exact memN_of_genAll hall (hpAl y) (tensor_leaves (hpAl y) (pv_leaves hU' hL' _)) (by omega) _
  · -- the grades vanish on the lattices of the relators
    have hv' : (Tr ((cornerEnum ι).symm c)).InL v := by
      rw [← (hTι c).2]
      exact hv
    exact gradeS_emod fac hne _ _ v (hgmL _ v hv') i
  · -- the grades are additive
    exact gradeS_add fac hne _ _ (hgmA _) v v' i

end RealizationAux

section RealizationSum

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {g : LoopGraph} (Od : OddDetectorData d)
  {m : ℕ} {oN : Fin m → (𝟙_ (NaturalCat Od.Xs) ⟶ 𝟙_ (NaturalCat Od.Xs))}
  {o_proj : ∀ i, UnitProj (naturalDagger Od.Xs) (oN i)} {o_orth : ∀ i j, i ≠ j → oN i ≫ oN j = 0}
  {o_sum : ∑ i, oN i = 𝟙 _} {cls : Fin m → Fin g.nv} {z : g.Pos → (𝟙_ (NaturalCat Od.Xs) ⟶ 𝟙_ _)}
  {z_proj : ∀ c, UnitProj (naturalDagger Od.Xs) (z c)} {o_le : ∀ i, oN i ≫ z (g.part (cls i)) = oN i}
  {U : Bool → NaturalCat Od.Xs} {k ℓ : ℕ}
  (F : CutFacts (oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U) k ℓ)
  (sums : HasOrthSums (naturalDagger Od.Xs))
  {κ : Type} [Fintype κ] [DecidableEq κ] {Zc : Od.Γ → TargetRanges (tcDagger Od.Xs Od.gens)}
  (hPD : PairData (DaggerKaroubi.monoidalDagger (tcDagger Od.Xs Od.gens)) (tcChain Od) Zc)
  {ι : Type} [Fintype ι] (a : ι → Fin m) [∀ c, Fact (UnitProj (naturalDagger Od.Xs) (oN (a c)))]
  (horthι : ∀ c c', c ≠ c' → oN (a c) ≫ oN (a c') = 0)
  (Dc : ∀ c, Bool → TargetRanges (Corner.dagger (d := tcDagger Od.Xs Od.gens) (o := tcUnit (oN (a c)))))
  (Rc : ∀ c, κ → TargetRanges (Corner.dagger (d := tcDagger Od.Xs Od.gens) (o := tcUnit (oN (a c)))))
  (Ds : Bool → TargetRanges (symDagger (naturalDagger Od.Xs) (oSum fun c => tcUnit (gens := Od.gens) (oN (a c))).hom))
  (Rs : κ → TargetRanges (symDagger (naturalDagger Od.Xs) (oSum fun c => tcUnit (gens := Od.gens) (oN (a c))).hom))
  (Gs : ∀ X Y : Word (Bool ⊕ κ), Set (real (gl Rs Ds) X ⟶ real (gl Rs Ds) Y))
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {Fr : RefFrobenius K} (Gn : BimFunctor (naturalDagger Od.Xs) Fr)

include F sums hPD horthι in
/-- **The graded realization at the sum of an orthogonal family of simple units** (Section 44 and Theorem 44.4):
`oddGradedRealizationSumAt` at the sum of the images of the units in `T_c`, whose underlying endomorphism of the
unit is the sum of the units. -/
theorem oddGradedRealizationSum
    (LL : LoopLetterFacts (oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U) k)
    (hc : g.Checks) (hk : g.nv ≤ k) (hℓ : ∀ r ∈ g.rels, r.length ≤ ℓ)
    {a' : ℕ} (hAlpha : ∀ c, AlphabetCL Od (tcUnit (oN (a c))) (Dc c) (Rc c) a')
    (hN : ∀ c, NormalColumns Od (tcUnit (oN (a c))) (Rc c) (Dc c) Zc)
    (hκ : Fintype.card κ ≤ 2 ^ (Fintype.card Od.Γ + 1))
    (OD : ∀ b, OrthDecomp (DaggerKaroubi.monoidalDagger (symDagger (naturalDagger Od.Xs)
      (oSum fun c => tcUnit (gens := Od.gens) (oN (a c))).hom)) (Ds b) (Fintype.card ι)
      fun j => flatSAt (o := fun c => oN (a c)) (oSum fun c => tcUnit (gens := Od.gens) (oN (a c))).hom
        (symRange_tcSum horthι) (cornerEnum ι j) (aD Od (a (cornerEnum ι j)) (Dc (cornerEnum ι j)) b))
    (OR : ∀ x, OrthDecomp (DaggerKaroubi.monoidalDagger (symDagger (naturalDagger Od.Xs)
      (oSum fun c => tcUnit (gens := Od.gens) (oN (a c))).hom)) (Rs x) (Fintype.card ι)
      fun j => flatSAt (o := fun c => oN (a c)) (oSum fun c => tcUnit (gens := Od.gens) (oN (a c))).hom
        (symRange_tcSum horthι) (cornerEnum ι j) (aR Od (a (cornerEnum ι j)) (Rc (cornerEnum ι j)) x))
    {E₀ d₀ mg : ℕ}
    (hall : GenAll (DaggerKaroubi.monoidalDagger (symDagger (naturalDagger Od.Xs)
      (oSum fun c => tcUnit (gens := Od.gens) (oN (a c))).hom)) Rs Ds Gs E₀ d₀)
    (hG : ∀ X Y, ∀ f ∈ Gs X Y, wleaves X + wleaves Y ≤ mg) (hd : oddD0 k ℓ a' mg ≤ d₀)
    {J : Type} [Fintype J] {nI : ℕ} (hJ : Fintype.card J ≤ nI) (cJ : J → ι) (Xz : J → List (Tok m Od.Γ))
    (hXz : ∀ y, (oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).FitsFrom (a (cJ y)) (a (cJ y)) (Xz y))
    (hXzl : ∀ y, (Xz y).length ≤ 2 * k + 1)
    {p kr c : ℕ} (hU : ∀ u, Fintype.card (Gn.obj (U u)).bim.ι ≤ p)
    (hC : ∀ q, Fintype.card (Gn.obj (Od.chainTc q).obj.obj).bim.ι ≤ p) (hkr : Fr.k ≤ kr)
    (hcc : ∀ l, Fintype.card ((Gn.ranges.restrictFull (SymRange (naturalDagger Od.Xs)
      (oSum fun c => tcUnit (gens := Od.gens) (oN (a c))).hom)).ranges.obj (gl Rs Ds l)).bim.ι ≤ c) :
    ∃ fac : ι → List ℕ, (∀ c, (fac c).length ≤ k ^ 2) ∧ (∀ c, ∀ f ∈ fac c, f ≤ LoopGraph.facBound k ℓ) ∧
      ∃ GR : GradedRealization (DaggerKaroubi.monoidalDagger (symDagger (naturalDagger Od.Xs)
          (oSum fun c => tcUnit (gens := Od.gens) (oN (a c))).hom)) Rs Ds Gs
          (Gn.ranges.restrictFull (SymRange (naturalDagger Od.Xs)
            (oSum fun c => tcUnit (gens := Od.gens) (oN (a c))).hom)).ranges
          (sumFac fac) (oddNS nI (Fintype.card Od.Γ) k ℓ a' p kr c) (oddW k ℓ a') (oddWo k ℓ) E₀
          (oddDmS k ℓ p kr),
        GR.brg = none ∧ (∀ x, Nonempty (GR.gc.ltr x).W.unit.ι) ∧ (∀ x l, Nonempty ((GR.gc.ltr x).W.letter l).ι) ∧
          (∀ r h, Nonempty (GR.gc.Rs.B r h).ι) ∧ (∀ z', Nonempty (GR.inp.A z').ι) ∧
          ∃ e : GR.inp.ι ≃ J, (∀ z', GR.inp.Z z' =
          flatSAt (o := fun c => oN (a c)) (oSum fun c => tcUnit (gens := Od.gens) (oN (a c))).hom
            (symRange_tcSum horthι) (cJ (e z')) (incl (Corner.dagger (d := naturalDagger Od.Xs)
            (o := oN (a (cJ (e z'))))) ((oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).inCorner
              (a (cJ (e z'))) (Xz (e z')) (hXz (e z')))) ∧ (GR.inp.v z').length ≤ inStrLen k ℓ) ∧
          ∃ (T : ∀ c : ι, LoopGraph.SpanTree g (cls (a c)))
            (G : ι → (Fin g.nv × g.Pos → ℤ) → Fin GR.gc.Φ.n → ℤ),
            (∀ c v, (T c).InL v → ∀ i, G c v i % (GR.gc.Φ.ord i : ℤ) = 0) ∧
            (∀ c v v' i, (G c (fun x => v x + v' x) i - (G c v i + G c v' i)) % (GR.gc.Φ.ord i : ℤ) = 0) ∧
            ∀ z', GR.inp.v z' = normStr GR.gc.Φ (G (cJ (e z')) ((T (cJ (e z'))).cnt
              (edgeStr (oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).lab (Xz (e z'))))) :=
  oddGradedRealizationSumAt Od F sums hPD a horthι Dc Rc _ Ds Rs Gs Gn (oSum_tcUnit_hom _) (symRange_tcSum horthι) LL hc
    hk hℓ hAlpha hN hκ OD OR hall hG hd hJ cJ Xz hXz hXzl hU hC hkr hcc

end RealizationSum

end SymPlGH.Decision.Loops.Cut
