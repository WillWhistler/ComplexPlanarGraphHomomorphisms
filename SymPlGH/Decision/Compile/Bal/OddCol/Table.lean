module

public import SymPlGH.Decision.Compile.Bal.OddCol.Inputs
public import SymPlGH.Evaluation.Odd.Record.LineBends

@[expose] public section

attribute [local simp] Function.swap

/-!
# The table of columns of the odd branch at the realization

Section 43, existence of a table: a table expressing each such map `U` as a sum of `B_{U,a} u_a` at its own
input line gives the tests by evaluation at the unit; with the detectors of Section 44 the resulting coefficients
`U u_a^*` are ambient (Theorem 44.4).

At the inputs of the odd column supply (`OddColumnInputs`), the expressions of Section 43 on the twisted lines over the
chain datum of the carriers (`tab`, in the category of words) satisfy the hypotheses of the existence lemma at the
realized passages of the detectors of the ambient (`passes`): the Gram (`lineGram`, from the realization of the column
projections and the finite type of the actual maps of the words), the positivity (at bimodules) and the projection
hypothesis (`lineProj`, from the projection rule Lemma 15.16 at the images of the words, carried along the unitaries
between the two realizations, `passNatural_conj`). So there is a table of at most `n` representatives (`exists_table`)
such that every leaf, every join of two representatives and every bend of a representative at a carrier vanishes or is
`u_a Gw(A)` for a map `A` of the words whose image in the ambient is natural for the detectors: the coefficient
`c⁻¹ u_a^† U` is the realization of an actual map, and a map whose realization intertwines the realized passages
intertwines the passages (`passNatural_of_realize`).

Evaluated at the unit of the line (`col`, Section 43: a bimodule map `u : L_g → F(T)` is determined by
`r = u(η)`), the columns of the rows are the images of the columns of the representatives under the realized
maps (`col_of_comp`).
-/

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open CategoryTheory MonoidalCategory Matrix
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal
open SymPlGH.Decision.Compile.Bal.OddPal SymPlGH.Decision.Compile.Bal.Graded SymPlGH.Decision.Branch
open SymPlGH.Decision.Run SymPlGH.Decision.Loops.Cut
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat
open SymPlGH.Evaluation.Odd.Detectors (PassNatural)

universe u v

/-! ### Naturality through a realization and along unitaries -/

section Realize

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

/-- **A map whose realization is natural for the realized passages is natural for the passages** (the converse of
`BimFunctor.realizePassage_natural`, as a realization is faithful). -/
theorem passNatural_of_realize (G : BimFunctor d F) {Xo Y Y' : C} {p : Passage d Xo Y} {p' : Passage d Xo Y'}
    {f : Y ⟶ Y'} (hf : PassNatural (G.realizePassage p) (G.realizePassage p') (G.map f)) : PassNatural p p' f := by
  unfold PassNatural at *
  apply G.injective
  change G.obj Xo ◁ G.map f ≫ (G.μ Xo Y').hom ≫ G.map p'.map ≫ (G.μ Y' Xo).inv =
    ((G.μ Xo Y).hom ≫ G.map p.map ≫ (G.μ Y Xo).inv) ≫ G.map f ▷ G.obj Xo at hf
  rw [G.map_comp, G.map_comp, G.map_whiskerLeft', G.map_whiskerRight']
  have h3 := congrArg (fun t => (G.μ Xo Y).inv ≫ t ≫ (G.μ Y' Xo).hom) hf
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc] at h3
  simpa only [Category.assoc] using h3

/-- **Naturality along unitaries**: a map is natural for two passages exactly when its conjugate by the unitaries is
natural for the passages carried along them. -/
theorem passNatural_conj {X Y Y' Z Z' : BimCat F} (φ : Y ≅ Y') (hφ : adj φ.hom = φ.inv) (χ : Z ≅ Z')
    (hχ : adj χ.hom = χ.inv) (p : Passage bimMonoidalDagger X Y) (p' : Passage bimMonoidalDagger X Z)
    (f : Y ⟶ Z) :
    PassNatural (conjPassage φ hφ p) (conjPassage χ hχ p') (φ.inv ≫ f ≫ χ.hom) ↔ PassNatural p p' f := by
  unfold PassNatural
  change X ◁ (φ.inv ≫ f ≫ χ.hom) ≫ (X ◁ χ.inv ≫ p'.map ≫ χ.hom ▷ X) =
      (X ◁ φ.inv ≫ p.map ≫ φ.hom ▷ X) ≫ (φ.inv ≫ f ≫ χ.hom) ▷ X ↔ _
  have e1 : X ◁ (φ.inv ≫ f ≫ χ.hom) ≫ (X ◁ χ.inv ≫ p'.map ≫ χ.hom ▷ X) =
      X ◁ φ.inv ≫ (X ◁ f ≫ p'.map) ≫ χ.hom ▷ X := by
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, MonoidalCategory.whiskerLeft_hom_inv_assoc]
  have e2 : (X ◁ φ.inv ≫ p.map ≫ φ.hom ▷ X) ≫ (φ.inv ≫ f ≫ χ.hom) ▷ X =
      X ◁ φ.inv ≫ (p.map ≫ f ▷ X) ≫ χ.hom ▷ X := by
    simp only [comp_whiskerRight, Category.assoc, MonoidalCategory.hom_inv_whiskerRight_assoc]
  rw [e1, e2]
  constructor
  · intro h
    exact (cancel_mono (χ.hom ▷ X)).1 ((cancel_epi (X ◁ φ.inv)).1 h)
  · intro h
    rw [h]

end Realize

/-! ### Vectors of lines: joins and bends -/

section LineVec

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

open scoped Kronecker

/-- An identification of lines keeps the unit. -/
theorem mat_eqToHom_lineObj_unit {a a' : K ≃⋆ₐ[ℂ] K} (h : a = a') :
    mat (eqToHom (congrArg (lineObj F) h)) *ᵥ unitVec F = unitVec F := by
  subst h
  simp

/-- The balanced quotient moves the right action of the left factor to the left action of the right factor. -/
theorem Eb_adj_right_left (X Y : BimCat F) (k : K) :
    (Eb X Y)ᴴ * (X.bim.right (MulOpposite.op k) ⊗ₖ (1 : Matrix Y.bim.ι Y.bim.ι ℂ)) =
      (Eb X Y)ᴴ * ((1 : Matrix X.bim.ι X.bim.ι ℂ) ⊗ₖ Y.bim.left k) :=
  (bc X Y).adj_balanced k

/-- **The value of a bend at the unit, at a cup through encodings fixed by the twisted unitary**
(Section 43: the passage
`L_g F(Y) → F(Y) L_g` sends `η ⋆ j(e_i)` to `j(e_i) ⋆ η`; Lemma 13.27): for a vector `v` of the carrier fixed by the
twisted unitary `U` of the line and a vector `r` of the line, the value of the bend at the cup class `[v ⊗ w]` with
`r` inserted between the legs is the class `[v ⊗ [r ⊗ w]]`. The separability element of the reference carries the
balancing across the twisted vector `r`. -/
theorem bendVec_eq {a : K ≃⋆ₐ[ℂ] K} {M P Q : BimCat F} (U : TwistIso a P P) (v : P.bim.ι → ℂ)
    (hv : U.U *ᵥ v = v) (w : Q.bim.ι → ℂ) (r : M.bim.ι → ℂ) (hr : TwistVec M a r) :
    (Eb P (M ⊗ Q))ᴴ *ᵥ (((1 : Matrix P.bim.ι P.bim.ι ℂ) ⊗ₖ (Eb M Q)ᴴ) *ᵥ
        fun x => ((U.U ⊗ₖ (1 : Matrix Q.bim.ι Q.bim.ι ℂ)) *ᵥ (Eb P Q *ᵥ ((Eb P Q)ᴴ *ᵥ
          fun p => v p.1 * w p.2))) (x.1, x.2.2) * r x.2.1) =
      balancedVec v (balancedVec r w) := by
  set e := F.toSeparability with he
  -- the balancing on `v ⊗ w`, then the twisted unitary on the first leg
  have h1 : (U.U ⊗ₖ (1 : Matrix Q.bim.ι Q.bim.ι ℂ)) *ᵥ (Eb P Q *ᵥ ((Eb P Q)ᴴ *ᵥ fun p => v p.1 * w p.2)) =
      ∑ l, fun p : P.bim.ι × Q.bim.ι =>
        (P.bim.right (MulOpposite.op (a (e.x l))) *ᵥ v) p.1 * (Q.bim.left (e.y l) *ᵥ w) p.2 := by
    rw [Matrix.mulVec_mulVec _ (Eb P Q), Eb_range]
    change (U.U ⊗ₖ (1 : Matrix Q.bim.ι Q.bim.ι ℂ)) *ᵥ ((∑ l, P.bim.right (MulOpposite.op (e.x l)) ⊗ₖ
      Q.bim.left (e.y l)) *ᵥ fun p => v p.1 * w p.2) = _
    rw [Matrix.sum_mulVec, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [kronecker_mulVec_prod, kronecker_mulVec_prod, Matrix.one_mulVec, Matrix.mulVec_mulVec,
      U.right_comm (e.x l), ← Matrix.mulVec_mulVec, hv]
  -- the quotient of the right pair moves the left action of `y_l` across the twisted vector `r`
  have h2 : ∀ l, (Eb M Q)ᴴ *ᵥ (fun z : M.bim.ι × Q.bim.ι => r z.1 * (Q.bim.left (e.y l) *ᵥ w) z.2) =
      (M ⊗ Q).bim.left (a (e.y l)) *ᵥ ((Eb M Q)ᴴ *ᵥ fun z => r z.1 * w z.2) := by
    intro l
    have k1 : (fun z : M.bim.ι × Q.bim.ι => r z.1 * (Q.bim.left (e.y l) *ᵥ w) z.2) =
        ((1 : Matrix M.bim.ι M.bim.ι ℂ) ⊗ₖ Q.bim.left (e.y l)) *ᵥ fun z => r z.1 * w z.2 := by
      rw [kronecker_mulVec_prod, Matrix.one_mulVec]
    rw [k1, Matrix.mulVec_mulVec, ← Eb_adj_right_left, ← Matrix.mulVec_mulVec, kronecker_mulVec_prod,
      Matrix.one_mulVec, hr (e.y l)]
    have k2 : (fun z : M.bim.ι × Q.bim.ι => (M.bim.left (a (e.y l)) *ᵥ r) z.1 * w z.2) =
        (M.bim.left (a (e.y l)) ⊗ₖ (1 : Matrix Q.bim.ι Q.bim.ι ℂ)) *ᵥ fun z => r z.1 * w z.2 := by
      rw [kronecker_mulVec_prod, Matrix.one_mulVec]
    rw [k2, Matrix.mulVec_mulVec, E_adj_left, ← Matrix.mulVec_mulVec]
    rfl
  -- the quotient of the outer pair moves the right action of `a(x_l)` to the left action on the right pair
  have h3 : ∀ l, (Eb P (M ⊗ Q))ᴴ *ᵥ (fun x : P.bim.ι × (M ⊗ Q).bim.ι =>
        (P.bim.right (MulOpposite.op (a (e.x l))) *ᵥ v) x.1 *
          ((M ⊗ Q).bim.left (a (e.y l)) *ᵥ ((Eb M Q)ᴴ *ᵥ fun z => r z.1 * w z.2)) x.2) =
      (Eb P (M ⊗ Q))ᴴ *ᵥ (fun x : P.bim.ι × (M ⊗ Q).bim.ι => v x.1 *
        ((M ⊗ Q).bim.left (a (e.x l * e.y l)) *ᵥ ((Eb M Q)ᴴ *ᵥ fun z => r z.1 * w z.2)) x.2) := by
    intro l
    rw [← Matrix.one_mulVec ((M ⊗ Q).bim.left (a (e.y l)) *ᵥ _), ← kronecker_mulVec_prod,
      Matrix.mulVec_mulVec, Eb_adj_right_left, ← Matrix.mulVec_mulVec, kronecker_mulVec_prod,
      Matrix.one_mulVec, Matrix.mulVec_mulVec, ← map_mul, ← map_mul]
  -- the whole value
  have hF : (fun x : P.bim.ι × (M.bim.ι × Q.bim.ι) =>
      ((U.U ⊗ₖ (1 : Matrix Q.bim.ι Q.bim.ι ℂ)) *ᵥ (Eb P Q *ᵥ ((Eb P Q)ᴴ *ᵥ fun p => v p.1 * w p.2))) (x.1, x.2.2) *
        r x.2.1) =
      ∑ l, fun x : P.bim.ι × (M.bim.ι × Q.bim.ι) =>
        (P.bim.right (MulOpposite.op (a (e.x l))) *ᵥ v) x.1 * (r x.2.1 * (Q.bim.left (e.y l) *ᵥ w) x.2.2) := by
    rw [h1]
    funext x
    simp only [Finset.sum_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [hF, Matrix.mulVec_sum, Matrix.mulVec_sum]
  have h4 : ∀ l, ((1 : Matrix P.bim.ι P.bim.ι ℂ) ⊗ₖ (Eb M Q)ᴴ) *ᵥ (fun x : P.bim.ι × (M.bim.ι × Q.bim.ι) =>
      (P.bim.right (MulOpposite.op (a (e.x l))) *ᵥ v) x.1 * (r x.2.1 * (Q.bim.left (e.y l) *ᵥ w) x.2.2)) =
      fun x : P.bim.ι × (M ⊗ Q).bim.ι => (P.bim.right (MulOpposite.op (a (e.x l))) *ᵥ v) x.1 *
        ((M ⊗ Q).bim.left (a (e.y l)) *ᵥ ((Eb M Q)ᴴ *ᵥ fun z => r z.1 * w z.2)) x.2 := by
    intro l
    have := kronecker_mulVec_prod (1 : Matrix P.bim.ι P.bim.ι ℂ) (Eb M Q)ᴴ
      (P.bim.right (MulOpposite.op (a (e.x l))) *ᵥ v) (fun z : M.bim.ι × Q.bim.ι => r z.1 *
        (Q.bim.left (e.y l) *ᵥ w) z.2)
    rw [Matrix.one_mulVec, h2 l] at this
    exact this
  simp only [h4, h3]
  rw [← Matrix.mulVec_sum]
  congr 1
  funext x
  simp only [Finset.sum_apply, ← Finset.mul_sum]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
  rw [← Finset.sum_apply, ← Matrix.sum_mulVec, ← map_sum, ← map_sum, e.sum_mul, map_one, map_one,
    Matrix.one_mulVec]
  rfl

/-- **The value of a bend at the unit, at a combination of cup classes** (`bendVec_eq` by linearity). -/
theorem bendVec_sum {a : K ≃⋆ₐ[ℂ] K} {M P Q : BimCat F} (U : TwistIso a P P) {ι₁ ι₂ : Type} [Fintype ι₁]
    [Fintype ι₂] (cf : ι₁ → ι₂ → ℂ) (v : ι₁ → P.bim.ι → ℂ) (hv : ∀ i, U.U *ᵥ v i = v i) (w : ι₂ → Q.bim.ι → ℂ)
    (r : M.bim.ι → ℂ) (hr : TwistVec M a r) :
    (Eb P (M ⊗ Q))ᴴ *ᵥ (((1 : Matrix P.bim.ι P.bim.ι ℂ) ⊗ₖ (Eb M Q)ᴴ) *ᵥ
        fun x => ((U.U ⊗ₖ (1 : Matrix Q.bim.ι Q.bim.ι ℂ)) *ᵥ (Eb P Q *ᵥ
          ∑ i, ∑ j, cf i j • balancedVec (v i) (w j))) (x.1, x.2.2) * r x.2.1) =
      ∑ i, ∑ j, cf i j • balancedVec (v i) (balancedVec r (w j)) := by
  have hins : ∀ Z : (P ⊗ Q).bim.ι → ℂ, (fun x : P.bim.ι × (M.bim.ι × Q.bim.ι) =>
      ((U.U ⊗ₖ (1 : Matrix Q.bim.ι Q.bim.ι ℂ)) *ᵥ (Eb P Q *ᵥ Z)) (x.1, x.2.2) * r x.2.1) =
      (Matrix.of fun (x : P.bim.ι × (M.bim.ι × Q.bim.ι)) (p : P.bim.ι × Q.bim.ι) =>
        if x.1 = p.1 ∧ x.2.2 = p.2 then r x.2.1 else 0) *ᵥ
        ((U.U ⊗ₖ (1 : Matrix Q.bim.ι Q.bim.ι ℂ)) *ᵥ (Eb P Q *ᵥ Z)) := by
    intro Z
    generalize ((U.U ⊗ₖ (1 : Matrix Q.bim.ι Q.bim.ι ℂ)) *ᵥ (Eb P Q *ᵥ Z)) = Y
    funext x
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, zero_mul]
    rw [Finset.sum_eq_single (x.1, x.2.2)]
    · simp [mul_comm]
    · intro b _ hb
      split_ifs with h
      · exact absurd (Prod.ext h.1.symm h.2.symm) hb
      · rfl
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [hins]
  simp only [Matrix.mulVec_sum, Matrix.mulVec_smul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  rw [← bendVec_eq U (v i) (hv i) (w j) r hr, hins]
  rfl

end LineVec

/-! ### The tail of a bend -/

section Tail

variable {Cw : Type u} [Category.{v} Cw] [MonoidalCategory Cw] [Preadditive Cw] [Linear ℂ Cw]
  [MonoidalPreadditive Cw] [MonoidalLinear ℂ Cw] {dw : MonoidalDagger Cw} {act : ActualClass dw}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

/-- The inverse right unitor of a letter, into the word of the letter. -/
def letterWord (D : ChainData dw act) (b : Bool) : D.letter b ⟶ D.wordObj [b] := (ρ_ (D.letter b)).inv

/-- The tensorator of a letter and a word, into the realized word with the letter in front. -/
def muCons (D : ChainData dw act) (G : BimFunctor dw F) (b : Bool) (a : List Bool) :
    G.obj (D.letter b) ⊗ G.obj (D.wordObj a) ⟶ G.obj (D.wordObj (b :: a)) := (G.μ (D.letter b) (D.wordObj a)).hom

/-- **The tail of a bend at the letter `b`** (`TwistLines.bendWord`): from `b ⊗ (T ⊗ !b)` realized letter by letter to
the realized word `b T !b`. -/
def bendTail (D : ChainData dw act) (G : BimFunctor dw F) (b : Bool) (a : List Bool) :
    G.obj (D.letter b) ⊗ (G.obj (D.wordObj a) ⊗ G.obj (D.letter (!b))) ⟶ G.obj (D.wordObj (b :: (a ++ [!b]))) :=
  (G.obj (D.letter b) ◁ ((G.μ (D.wordObj a) (D.letter (!b))).hom ≫
    G.map ((D.wordObj a ◁ letterWord D (!b)) ≫ (D.appendIso a [!b]).inv))) ≫ muCons D G b (a ++ [!b])

/-- The bent word map is the line bend through the twisted passage followed by the bend tail. -/
theorem bendWord_eq {D : ChainData dw act} {G : BimFunctor dw F} (Tl : TwistLines D G) (b : Bool) {g : Tl.Gl}
    {a : List Bool} (u : lineObj F (Tl.aut g) ⟶ G.obj (D.wordObj a)) :
    Tl.bendWord b u = lineBend (TwistLines.realCup D G b) (linePass (Tl.twist g b)) u ≫ bendTail D G b a := rfl

end Tail

/-! ### The table -/

namespace OddColumnInputs

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  {x : OddInts} {c : SheetCode} {w : PrimCert} {Od : OddDetectorData d} {G : BimFunctor d F}
  (I : OddColumnInputs x c w Od G)

/-- **The line data of the table** (for Theorem 44.4): the twisted lines with the leaves of the inputs on the carrier
words of their rows. -/
abbrev tab : LineData (BimCat F) := I.Tl.lineData I.m I.ll (fun i => leafWordD I.cc (I.grp i)) I.lst

/-- **The realized passages of the detectors through the carrier words** (Section 43; the unitary passages
`r^X_T`). -/
abbrev passes (y : Od.Γ) : WordPassages bimMonoidalDagger I.tab :=
  tabPassages G I.E I.ψ I.ψ_unitary I.Tl I.m I.ll (fun i => leafWordD I.cc (I.grp i)) I.lst (Od.Xs y)

/-- The tuple bound `n` of Theorem 44.4 at the integers. -/
abbrev tabN (_I : OddColumnInputs x c w Od G) : ℕ := oddTableN (oddTableQ x.1 x.2.1) x.2.1

/-- **The column of an expression**: its value at the unit of its line. -/
def col {g : I.Tl.Gl} (e : LineExpr I.tab g) : (I.Gw.obj (I.D.wordObj e.wd)).bim.ι → ℂ := mat e.ev *ᵥ unitVec F

/-- The realization of the image of a map of the words, carried by the unitaries, is the realization of the map. -/
theorem ψ_conj {X Y : I.Cw} (f : X ⟶ Y) : (I.ψ X).inv ≫ G.map (I.E.map f) ≫ (I.ψ Y).hom = I.Gw.map f := by
  rw [I.ψ_natural, Iso.inv_hom_id_assoc]

/-- **A map of the words whose image is natural for a detector has its realization natural for the realized passages
through the words.** -/
theorem natural_passes_of_natural {y : Od.Γ} {T T' : List Bool} {f : I.D.wordObj T ⟶ I.D.wordObj T'}
    (hf : (Od.Xs y).Natural (I.E.map f)) : (I.passes y).Natural (w := T) (w' := T') (I.Gw.map f) := by
  have h := G.realizePassage_natural (p := (Od.Xs y).passageAt (I.E.obj (I.D.wordObj T)))
    (p' := (Od.Xs y).passageAt (I.E.obj (I.D.wordObj T'))) hf
  rw [← passNatural_conj (I.ψ _) (I.ψ_unitary _) (I.ψ _) (I.ψ_unitary _), I.ψ_conj] at h
  exact h

/-- **A map of the words whose realization is natural for the realized passages has its image natural.** -/
theorem natural_of_natural_passes {y : Od.Γ} {T T' : List Bool} {f : I.D.wordObj T ⟶ I.D.wordObj T'}
    (hf : (I.passes y).Natural (w := T) (w' := T') (I.Gw.map f)) : (Od.Xs y).Natural (I.E.map f) := by
  have h : PassNatural (G.realizePassage ((Od.Xs y).passageAt (I.E.obj (I.D.wordObj T))))
      (G.realizePassage ((Od.Xs y).passageAt (I.E.obj (I.D.wordObj T')))) (G.map (I.E.map f)) := by
    rw [← passNatural_conj (I.ψ _) (I.ψ_unitary _) (I.ψ _) (I.ψ_unitary _), I.ψ_conj]
    exact hf
  exact passNatural_of_realize G h

/-- **The column projections are realized actual maps** (Section 44). -/
theorem realProj : I.Tl.RealProj (m := I.m) (ll := I.ll) (lw := fun i => leafWordD I.cc (I.grp i)) (lst := I.lst) :=
  fun g e => by
    obtain ⟨A, hA, he⟩ := I.amb g e e
    exact ⟨A, 1, hA, by rw [one_smul]; exact he⟩

/-- **The Gram hypothesis of the table** (Theorem 44.4 and Lemma 13.3). -/
theorem lineGram : LineGram bimMonoidalDagger I.tab :=
  I.Tl.lineGram_of_real I.D.finite I.realProj

/-- **The projection hypothesis of the table** (Lemma 15.16 and Theorem 44.4): the column projection `U U^†` of
every expression is the realization of an actual map `A`; the Gram makes `A` idempotent up to a nonzero scale (or the
expression vanishes), the projection rule makes its image natural, and so the projection is natural for the realized
passages. -/
theorem lineProj : WordPassages.LineProj I.passes := by
  intro g e y
  obtain ⟨c', h, hg, hh, -⟩ := I.lineGram g e
  obtain ⟨A, hA, he⟩ := I.amb g e e
  by_cases hc' : c' = 0
  · rw [linePos_bimCat _ g e c' h hg hc', Limits.comp_zero]
    exact PassNatural.zero
  -- the Gram makes `U U†` idempotent up to `c'`
  have hsq : (adj e.ev ≫ e.ev) ≫ (adj e.ev ≫ e.ev) = c' • (adj e.ev ≫ e.ev) := by
    calc (adj e.ev ≫ e.ev) ≫ (adj e.ev ≫ e.ev) = adj e.ev ≫ (e.ev ≫ adj e.ev) ≫ e.ev := by
          simp only [Category.assoc]
      _ = c' • (adj e.ev ≫ e.ev) := by
          change adj e.ev ≫ (e.ev ≫ bimMonoidalDagger.adjoint e.ev) ≫ e.ev = _
          rw [hg, Linear.smul_comp, Linear.comp_smul, hh]
  have hAA : A ≫ A = c' • A := by
    apply I.Gw.injective
    rw [I.Gw.map_comp, map_smul, ← he, hsq]
  have hidem : (c'⁻¹ • A) ≫ (c'⁻¹ • A) = c'⁻¹ • A := by
    rw [Linear.smul_comp, Linear.comp_smul, hAA, smul_smul, smul_smul]
    first | refine congrArg (fun t => t • _) ?_ | congr 1
    field_simp
  have hn := I.natural_passes_of_natural (I.rule y e.wd A c' hA hc' hidem)
  rw [map_smul] at hn
  have hn' := PassNatural.smul c' hn
  rw [smul_smul, mul_inv_cancel₀ hc', one_smul, ← he] at hn'
  exact hn'

/-- **The table of columns at the realization** (Section 43; Theorem 44.4): at most `n` representatives,
each nonzero of depth at most `n`, such that every leaf, every join of two representatives and every bend of a
representative at a carrier vanishes or is `u_a Gw(A)` on the same line, for a map `A` of the words whose image in the
ambient is natural for the detectors. -/
theorem exists_table : ∃ reps : List (Σ g, LineExpr I.tab g), reps.length ≤ I.tabN ∧
    (∀ r ∈ reps, r.2.depth ≤ I.tabN ∧ r.2.ev ≠ 0) ∧
    ∀ e ∈ LineExpr.rowsOver reps [false, true], e.2.ev = 0 ∨ ∃ r ∈ reps, ∃ (hg : r.1 = e.1)
      (A : I.D.wordObj r.2.wd ⟶ I.D.wordObj e.2.wd), (∀ y, (Od.Xs y).Natural (I.E.map A)) ∧
        r.2.ev ≫ I.Gw.map A = eqToHom (congrArg I.tab.Lo hg) ≫ e.2.ev := by
  obtain ⟨reps, hlen, hreps, hrow⟩ :=
    WordPassages.exists_line_table I.passes I.tabN [false, true] I.lineGram (linePos_bimCat _) I.lineProj I.tup
  refine ⟨reps, hlen, hreps, fun e he => ?_⟩
  rcases hrow e he with h0 | ⟨r, hr, hg, B, hB, hrB⟩
  · exact Or.inl h0
  · right
    obtain ⟨g, r⟩ := r
    obtain ⟨g', e⟩ := e
    dsimp only at hg hB hrB ⊢
    subst hg
    simp only [eqToHom_refl, Category.id_comp] at hrB ⊢
    obtain ⟨cr, hh, hcr, hhr, -⟩ := I.lineGram g r
    have hc : cr ≠ 0 := fun h0 => (hreps ⟨g, r⟩ hr).2 (linePos_bimCat _ g r cr hh hcr h0)
    obtain ⟨A, -, hA⟩ := I.amb g e r
    refine ⟨⟨g, r⟩, hr, rfl, cr⁻¹ • A, fun y => ?_, ?_⟩
    · -- the coefficient `c⁻¹ u^† U` is natural for the realized passages
      have hP : (I.passes y).Natural (adj r.ev ≫ r.ev) := I.lineProj g r y
      have hnat : (I.passes y).Natural (cr⁻¹ • ((adj r.ev ≫ r.ev) ≫ B)) :=
        PassNatural.smul _ (PassNatural.comp hP (hB y))
      have heq : cr⁻¹ • ((adj r.ev ≫ r.ev) ≫ B) = I.Gw.map (cr⁻¹ • A) := by
        rw [Category.assoc, hrB, hA, map_smul]
      rw [heq] at hnat
      exact I.natural_of_natural_passes hnat
    · -- `u_a (c⁻¹ u_a^† U) = h U = U`
      have hhe : hh ≫ e.ev = e.ev := by rw [← hrB, ← Category.assoc, hhr]
      rw [eqToHom_refl, Category.id_comp]
      change r.ev ≫ I.Gw.map (cr⁻¹ • A) = e.ev
      rw [map_smul, Linear.comp_smul, ← hA, ← Category.assoc]
      change cr⁻¹ • ((r.ev ≫ bimMonoidalDagger.adjoint r.ev) ≫ e.ev) = e.ev
      rw [hcr, Linear.smul_comp, smul_smul, inv_mul_cancel₀ hc, one_smul, hhe]

/-- **The column of a row is the image of the column of its representative** (Section 43: evaluation at the unit). -/
theorem col_of_comp {g : I.Tl.Gl} (r e : LineExpr I.tab g) (A : I.D.wordObj r.wd ⟶ I.D.wordObj e.wd)
    (h : r.ev ≫ I.Gw.map A = e.ev) : mat (I.Gw.map A) *ᵥ I.col r = I.col e := by
  rw [col, col, ← h, mat_comp_mulVec]

/-- **The column of a join** (Section 43: maps on `L_g`, `L_h` are joined by their balanced tensor product, which sends
the unit to the product of the units): the balanced product of the columns, carried into the
realized concatenated word. -/
theorem col_join {g g' : I.Tl.Gl} (e : LineExpr I.tab g) (e' : LineExpr I.tab g') :
    I.col (LineExpr.join e e') = mat (I.Gw.map (I.D.appendIso e.wd e'.wd).inv) *ᵥ
      (mat (I.Gw.μ (I.D.wordObj e.wd) (I.D.wordObj e'.wd)).hom *ᵥ balancedVec (I.col e) (I.col e')) := by
  change mat (I.Tl.joinWord e.ev e'.ev) *ᵥ unitVec F = _
  unfold TwistLines.joinWord
  rw [mat_comp_mulVec, mat_comp_mulVec, mat_comp_mulVec, mat_eqToHom_lineObj_unit (I.Tl.aut_mul g g'),
    lineJoin_unit]
  rfl

/-- **The column of a bend at a carrier** (Section 43: for `u` on `L_g`, the opened cup is inserted
to the right of `L_g`,
`L_g` passes
through `F(Y)` and `u` acts on the middle leg, which gives the third test): the encoded literal cup of
the carrier with the column inserted between its legs, `Σ_{ij} cup_{ij} [j(e_i) ⊗ [r ⊗ j(e_j)]]`, carried into the
realized word `y T yᵛ`. -/
theorem col_bend (y : Bool) {g : I.Tl.Gl} (e : LineExpr I.tab g) :
    I.col (LineExpr.bend y e) = mat (bendTail I.D I.Gw y e.wd) *ᵥ
        ∑ i : Fin (litQ I.cc), ∑ j : Fin (litQ I.cc), cupLit I.cc y (i * litQ I.cc + j) 0 •
          balancedVec (I.enc y i) (balancedVec (I.col e) (I.enc (!y) j)) := by
  change mat (I.Tl.bendWord y e.ev) *ᵥ unitVec F = _
  rw [bendWord_eq, mat_comp_mulVec, mat_lineBend_unit, I.cup_val,
    bendVec_sum (I.Tl.twist g y) (fun (i j : Fin (litQ I.cc)) => cupLit I.cc y (i * litQ I.cc + j) 0)
      (fun (i : Fin (litQ I.cc)) => I.enc y i) (fun i => I.twist_fix g y i)
      (fun (j : Fin (litQ I.cc)) => I.enc (!y) j) (mat e.ev *ᵥ unitVec F) (twistVec_unit e.ev)]
  rfl

/-- **The lengths of the carrier words of the expressions** (Section 43: all representative words have length at most
`2^n w`): an expression of depth `k` has a word of at most `2^k w` letters, `w` the leaf length bound of the
integers. -/
theorem wd_length_le {g : I.Tl.Gl} (e : LineExpr I.tab g) : e.wd.length ≤ 2 ^ e.depth * x.2.2.1 :=
  LineExpr.len_wd_le (T := I.tab) List.length I.two_le (fun i => I.leaf_len (I.grp i))
    (fun _ _ => List.length_append) (fun y a => by simp) e

/-- The column of a row equal to its representative followed by a realized map, across an identification of lines. -/
theorem col_of_comp_eqToHom {g g' : I.Tl.Gl} (r : LineExpr I.tab g) (e : LineExpr I.tab g') (hg : g = g')
    (A : I.D.wordObj r.wd ⟶ I.D.wordObj e.wd)
    (h : r.ev ≫ I.Gw.map A = eqToHom (congrArg I.tab.Lo hg) ≫ e.ev) : mat (I.Gw.map A) *ᵥ I.col r = I.col e := by
  subst hg
  simp only [eqToHom_refl, Category.id_comp] at h
  exact I.col_of_comp r e A h

/-- **The table of columns at the realization** (Section 43 and Theorem 44.4, evaluated at the units of the lines): the
representatives, and for every leaf, every join of two representatives and every bend of a representative at a
carrier, either a vanishing column or a representative and a map of the words, with image natural for the detectors,
whose realization carries the column of the representative to the column of the row. -/
structure RealTable where
  reps : List (Σ g, LineExpr I.tab g)
  len_le : reps.length ≤ I.tabN
  depth_le : ∀ r ∈ reps, r.2.depth ≤ I.tabN
  /-- The representative of a leaf. -/
  leafRep : ∀ i : Fin I.m,
    Option (Σ a : Fin reps.length, I.D.wordObj (reps.get a).2.wd ⟶ I.D.wordObj (leafWordD I.cc (I.grp i)))
  leafRep_none : ∀ i, leafRep i = none → I.col (LineExpr.leaf (T := I.tab) i) = 0
  leafRep_some : ∀ i t, leafRep i = some t → (∀ y, (Od.Xs y).Natural (I.E.map t.2)) ∧
    I.col (LineExpr.leaf (T := I.tab) i) = mat (I.Gw.map t.2) *ᵥ I.col (reps.get t.1).2
  /-- The representative of the join of two representatives. -/
  joinRep : ∀ a b : Fin reps.length, Option (Σ a' : Fin reps.length,
    I.D.wordObj (reps.get a').2.wd ⟶ I.D.wordObj ((reps.get a).2.wd ++ (reps.get b).2.wd))
  joinRep_none : ∀ a b, joinRep a b = none → I.col (LineExpr.join (reps.get a).2 (reps.get b).2) = 0
  joinRep_some : ∀ a b t, joinRep a b = some t → (∀ y, (Od.Xs y).Natural (I.E.map t.2)) ∧
    I.col (LineExpr.join (reps.get a).2 (reps.get b).2) = mat (I.Gw.map t.2) *ᵥ I.col (reps.get t.1).2
  /-- The representative of the bend of a representative at a carrier. -/
  bendRep : ∀ (y : Bool) (a : Fin reps.length), Option (Σ a' : Fin reps.length,
    I.D.wordObj (reps.get a').2.wd ⟶ I.D.wordObj (y :: ((reps.get a).2.wd ++ [!y])))
  bendRep_none : ∀ y a, bendRep y a = none → I.col (LineExpr.bend y (reps.get a).2) = 0
  bendRep_some : ∀ y a t, bendRep y a = some t → (∀ y', (Od.Xs y').Natural (I.E.map t.2)) ∧
    I.col (LineExpr.bend y (reps.get a).2) = mat (I.Gw.map t.2) *ᵥ I.col (reps.get t.1).2

/-- **Every row of the table vanishes or is a realized natural image of a representative**, indexed by the position of
the representative in the list. -/
theorem rep_of_mem (reps : List (Σ g, LineExpr I.tab g))
    (hrow : ∀ e ∈ LineExpr.rowsOver reps [false, true], e.2.ev = 0 ∨ ∃ r ∈ reps, ∃ (hg : r.1 = e.1)
      (A : I.D.wordObj r.2.wd ⟶ I.D.wordObj e.2.wd), (∀ y, (Od.Xs y).Natural (I.E.map A)) ∧
        r.2.ev ≫ I.Gw.map A = eqToHom (congrArg I.tab.Lo hg) ≫ e.2.ev)
    (e : Σ g, LineExpr I.tab g) (he : e ∈ LineExpr.rowsOver reps [false, true]) :
    I.col e.2 = 0 ∨ ∃ (a : Fin reps.length) (A : I.D.wordObj (reps.get a).2.wd ⟶ I.D.wordObj e.2.wd),
      (∀ y, (Od.Xs y).Natural (I.E.map A)) ∧ I.col e.2 = mat (I.Gw.map A) *ᵥ I.col (reps.get a).2 := by
  rcases hrow e he with h0 | ⟨r, hr, hg, A, hA, hrA⟩
  · left
    rw [col, h0]
    simp
  · right
    obtain ⟨n, hn⟩ := List.get_of_mem hr
    subst hn
    exact ⟨n, A, hA, (I.col_of_comp_eqToHom _ _ hg A hrA).symm⟩

/-- **The table of columns at the realization exists** (Section 43 and Theorem 44.4). -/
theorem exists_realTable : Nonempty I.RealTable := by
  classical
  obtain ⟨reps, hlen, hreps, hrow⟩ := I.exists_table
  have mleaf : ∀ i : Fin I.m, (⟨I.tab.ll i, LineExpr.leaf (T := I.tab) i⟩ : Σ g, LineExpr I.tab g) ∈
      LineExpr.rowsOver reps [false, true] := fun i =>
    List.mem_append_left _ (List.mem_append_left _ (List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩))
  have mjoin : ∀ a b : Fin reps.length, (⟨I.tab.jl (reps.get a).1 (reps.get b).1,
      LineExpr.join (reps.get a).2 (reps.get b).2⟩ : Σ g, LineExpr I.tab g) ∈
      LineExpr.rowsOver reps [false, true] := fun a b =>
    List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨reps.get a, List.get_mem _ _,
      List.mem_map.2 ⟨reps.get b, List.get_mem _ _, rfl⟩⟩))
  have mbend : ∀ (y : Bool) (a : Fin reps.length), (⟨(reps.get a).1, LineExpr.bend y (reps.get a).2⟩ :
      Σ g, LineExpr I.tab g) ∈ LineExpr.rowsOver reps [false, true] := fun y a =>
    List.mem_append_right _ (List.mem_flatMap.2 ⟨y, by cases y <;> simp,
      List.mem_map.2 ⟨reps.get a, List.get_mem _ _, rfl⟩⟩)
  have hl := fun i => I.rep_of_mem reps hrow _ (mleaf i)
  have hj := fun a b => I.rep_of_mem reps hrow _ (mjoin a b)
  have hb := fun y a => I.rep_of_mem reps hrow _ (mbend y a)
  exact ⟨{
    reps := reps
    len_le := hlen
    depth_le := fun r hr => (hreps r hr).1
    leafRep := fun i => if h : I.col (LineExpr.leaf (T := I.tab) i) = 0 then none else
      some ⟨((hl i).resolve_left h).choose, ((hl i).resolve_left h).choose_spec.choose⟩
    leafRep_none := fun i hi => by
      by_contra h
      simp only [h, ↓reduceDIte, reduceCtorEq] at hi
    leafRep_some := fun i t ht => by
      by_cases h : I.col (LineExpr.leaf (T := I.tab) i) = 0
      · simp only [h, ↓reduceDIte, reduceCtorEq] at ht
      · simp only [h, ↓reduceDIte, Option.some.injEq] at ht
        subst ht
        exact ((hl i).resolve_left h).choose_spec.choose_spec
    joinRep := fun a b => if h : I.col (LineExpr.join (reps.get a).2 (reps.get b).2) = 0 then none else
      some ⟨((hj a b).resolve_left h).choose, ((hj a b).resolve_left h).choose_spec.choose⟩
    joinRep_none := fun a b hi => by
      by_contra h
      simp only [h, ↓reduceDIte, reduceCtorEq] at hi
    joinRep_some := fun a b t ht => by
      by_cases h : I.col (LineExpr.join (reps.get a).2 (reps.get b).2) = 0
      · simp only [h, ↓reduceDIte, reduceCtorEq] at ht
      · simp only [h, ↓reduceDIte, Option.some.injEq] at ht
        subst ht
        exact ((hj a b).resolve_left h).choose_spec.choose_spec
    bendRep := fun y a => if h : I.col (LineExpr.bend y (reps.get a).2) = 0 then none else
      some ⟨((hb y a).resolve_left h).choose, ((hb y a).resolve_left h).choose_spec.choose⟩
    bendRep_none := fun y a hi => by
      by_contra h
      simp only [h, ↓reduceDIte, reduceCtorEq] at hi
    bendRep_some := fun y a t ht => by
      by_cases h : I.col (LineExpr.bend y (reps.get a).2) = 0
      · simp only [h, ↓reduceDIte, reduceCtorEq] at ht
      · simp only [h, ↓reduceDIte, Option.some.injEq] at ht
        subst ht
        exact ((hb y a).resolve_left h).choose_spec.choose_spec }⟩

end OddColumnInputs

end SymPlGH.Decision.Compile.Bal.OddCol
