module

public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerValueCount
public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerValueCorrect
public import SymPlGH.Evaluation.Ordinary.Twins

/-!
# The record identity of the compiled expression

Theorem 17.23 (twin sums, `U = S/√q`, the factor `c = (c₀√q)^{|E|}` with the
removed normalizations), Lemmas 6.1, 17.8 and 17.9.

For a presentation in normal form `M(x, y) = β_x β_y S(C x, C y)` (`PhysicalLink`: the edge
matrix `U` with `s U = S`, the weights with `κ(ℓ) wt(ℓ, C) = Σ_{x ∈ C} β_x^{r}`, the period
`β^N = 1`) the value of the input is the compiled scalar times the value of the compiled expression
(`compiledValueIdentity`): the class sum of the walk is the twin sum of the walk graph
(`sum_twins`), which is the homomorphism sum of the input graph (`sum_walkIso`). When the lines
cannot be collected the value is zero (`ZeroOnFailedTransport`, Lemma 17.9); the single vertex
is closed by its scalar.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Odd.Record SymPlGH.Geometry
open PlanarCounting.Statement SymPlGH.GHStatement

variable {N : ℕ} {W : Type} {q : ℕ} (P : Presentation q)
  {L : ExactFieldPresentation} {T : TypedRecordTables L} (ρ : CompiledRoles T N W)
  {𝕜 : Type} [CommRing 𝕜] (ι' : P.field.K →+* 𝕜) (κ' : L.K →+* 𝕜)

/-- **The physical link** of the class coordinates to the presentation: the normal form of the
interaction, the period of the phases, the edge matrix and the weights, the single vertex, and the
symmetry of the edge matrix. -/
structure PhysicalLink {n : ℕ} (U : Fin n → Fin n → 𝕜) (wt : LineLetter N → Fin n → 𝕜)
    (s single : L.K) (κ : LineLetter N → L.K) (cls : Fin q → Fin n) (β : Fin q → 𝕜)
    (Sc : Fin n → Fin n → 𝕜) : Prop where
  table : ∀ x y, ι' (P.interaction.table x y) = β x * β y * Sc (cls x) (cls y)
  period : ∀ x, β x ^ N = 1
  edge : ∀ C D, κ' s * U C D = Sc C D
  weight : ∀ ℓ C, κ' (κ ℓ) * wt ℓ C =
    ∑ x ∈ Finset.univ.filter (fun x => cls x = C), β x ^ (ℓ.1 : ℕ)
  single : κ' single * (n : 𝕜) = (q : 𝕜)
  symm : ∀ C D, U C D = U D C

/-- **The zero case** (Lemma 17.9): an input whose lines cannot be collected into neutral words
has value zero. -/
def ZeroOnFailedTransport (hN : 0 < N) (collect : List (LineLetter N) → Option (List W))
    (code : NonemptyConnectedPublicGraphInput → PlaneTreeCode) : Prop :=
  ∀ G, collect (consumedLines hN (code G).2.1) = none → value P G.val.val = 0

/-- The product of `f` over `List.range m` is the product over `Finset.range m`. -/
theorem list_prod_range_map {M : Type} [CommMonoid M] (f : ℕ → M) : ∀ m : ℕ,
    ((List.range m).map f).prod = ∏ i ∈ Finset.range m, f i
  | 0 => rfl
  | m + 1 => by
    rw [List.range_succ, List.map_append, List.prod_append, list_prod_range_map f m,
      Finset.prod_range_succ]
    simp

/-- If `b ^ N = 1` then `b ^ (d % N) = b ^ d`. -/
theorem pow_mod_period {R : Type} [Monoid R] {N : ℕ} {b : R} (hb : b ^ N = 1) (d : ℕ) :
    b ^ (d % N) = b ^ d := by
  conv_rhs => rw [← Nat.mod_add_div d N, pow_add, pow_mul, hb, one_pow, mul_one]

/-- The residue of the weight line of a vertex is its degree modulo `N`. -/
theorem vertexLine_fst (hN : 0 < N) (steps : List WalkStep) (v : ℕ) :
    ((vertexLine hN steps v).1 : ℕ) = degreeAt steps v % N := by
  unfold vertexLine; split_ifs <;> rfl

/-- **The record identity of the compiled expression** (Lemma 17.22): for every nonempty
connected input, `ι(Z(G)) = κ(c(G)) · value(e(G))` for the compiled expression `e(G)` of a correct
plane tree code and the compiled scalar `c(G)`, from the role laws, the physical link and the zero
case. -/
theorem compiledValueIdentity (hN : 0 < N) (collect : List (LineLetter N) → Option (List W))
    (hcollect : ∀ occ bs, collect occ = some bs → (bs.flatMap ρ.words).Perm occ)
    (code : NonemptyConnectedPublicGraphInput → PlaneTreeCode)
    (hcode : ∀ G : NonemptyConnectedPublicGraphInput,
      PlaneTreeCorrectOn (farOne G.val.val.val.edges)
        ((List.range G.val.val.val.vertices).map fun i => (false, i))
        G.val.val.val.edges.length (legsOne G.val.val.val.edges) (code G))
    (s single : L.K) (κ : LineLetter N → L.K) (dim : Fin T.letters → ℕ)
    (mat : ∀ k, Matrix (WordIdx dim (T.signature.output k)) (WordIdx dim (T.signature.input k)) 𝕜)
    {n : ℕ} (hn : 0 < n) (cc : ClassCoords ρ (𝕜 := 𝕜) dim n) {U : Fin n → Fin n → 𝕜}
    {wt : LineLetter N → Fin n → 𝕜} (hlaws : RoleLaws cc mat U wt) {cls : Fin q → Fin n}
    {β : Fin q → 𝕜} {Sc : Fin n → Fin n → 𝕜}
    (hphys : PhysicalLink P ι' κ' U wt s single κ cls β Sc)
    (hzero : ZeroOnFailedTransport P hN collect code) :
    CompiledValueIdentity P (fun G => compiledExprOf ρ hN collect (code G))
      (fun G => compiledScalar hN collect s single κ (code G)) ι' κ' dim mat := by
  intro G
  have hc := hcode G
  set c₀ : Fin n := ⟨0, hn⟩
  set h : G.val.val.val.Valid := Classical.choose G.val.val.property with hh
  obtain ⟨I⟩ := walkIso_of_correct h hc
  have hval0 : value P G.val.val = ∑ τ : Fin G.val.val.val.vertices → Fin q,
      ∏ e : Fin G.val.val.val.edges.length,
        P.interaction.table (τ ((G.val.val.val.toGraph h).src e)) (τ ((G.val.val.val.toGraph h).dst e)) :=
    value_eq_inputGraph P G.val.val
  dsimp only
  rcases hcol : collect (consumedLines hN (code G).2.1) with _ | blocks
  · simp only [compiledScalar, hcol, map_zero, zero_mul]
    rw [hzero G hcol, map_zero]
  · by_cases hne : (code G).2.1 = []
    · have hval := value_compiledExprOf_counit cc mat hlaws hN collect (code G) (Or.inl hne)
      simp only [compiledScalar, hcol]
      simp only [hne, ↓reduceIte]
      rw [hval, hphys.single]
      have hE : G.val.val.val.edges.length = 0 := by
        have := Fintype.card_congr I.edge
        simp only [Fintype.card_fin] at this
        rw [← this, Fintype.card_eq_zero_iff]
        constructor
        intro j
        have := j.1.isLt
        simp [hne] at this
      have hV : G.val.val.val.vertices = 1 := by
        have := Fintype.card_congr I.vert
        simp only [Fintype.card_fin] at this
        rw [← this]
        simp [vertexCountN, hne]
      rw [hval0, map_sum]
      have hemp : IsEmpty (Fin G.val.val.val.edges.length) := by rw [hE]; infer_instance
      simp [Finset.univ_eq_empty, hV]
    · have hv := validWalk_of_correct hc
      have hl := legsPaired_of_correct hc legsOne_fst_all
      rw [value_compiledExprOf_correct cc mat hlaws hN c₀ collect hc legsOne_fst_all hcollect hne
        blocks hcol]
      simp only [compiledScalar, hcol]
      simp only [hne, ↓reduceIte]
      rw [compiledEdgeCount_of_correct hc]
      have hcardE : G.val.val.val.edges.length = Fintype.card (OutPos (code G).2.1) := by
        rw [Fintype.card_congr I.edge, Fintype.card_fin]
      set X : 𝕜 := ∑ σ : Fin (vertexCountN (code G).2.1) → Fin n,
        (∏ v : Fin (vertexCountN (code G).2.1),
          ∑ x ∈ Finset.univ.filter (fun x => cls x = σ v), β x ^ degreeAt (code G).2.1 v) *
        ∏ e : OutPos (code G).2.1,
          Sc (σ ((walkGraph hv hl).src e)) (σ ((walkGraph hv hl).dst e)) with hX
      -- the value of the input
      have hL : ι' (value P G.val.val) = X := by
        rw [hval0, map_sum]
        simp only [map_prod]
        rw [← sum_walkIso hv hl I (fun x y => ι' (P.interaction.table x y))
          (fun x y => by rw [P.interaction.symmetric])]
        simp only [hphys.table]
        have ht := sum_twins (walkGraph hv hl) cls (1 : 𝕜) β Sc
        simp only [one_mul, one_pow] at ht
        rw [ht, hX]
        refine Finset.sum_congr rfl fun σ _ => ?_
        first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
        refine Finset.prod_congr rfl fun v _ => ?_
        rw [Finset.sum_filter, degree_walkGraph hv hl v]
      -- the compiled side
      have hR : κ' (s ^ Fintype.card (OutPos (code G).2.1) *
          ((List.range (vertexCountN (code G).2.1)).map
            fun v => κ (vertexLine hN (code G).2.1 v)).prod) *
          walkClassSum c₀ (code G).2.1 hN U wt = X := by
        unfold walkClassSum
        rw [Finset.mul_sum, hX]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [mul_assoc (∏ v : Fin (vertexCountN (code G).2.1), _), walkEdges_eq hv hl c₀ U hphys.symm σ]
        rw [map_mul, map_pow, map_list_prod, List.map_map, list_prod_range_map, Finset.prod_range]
        have hw : ∀ v : Fin (vertexCountN (code G).2.1),
            (κ' ∘ fun v => κ (vertexLine hN (code G).2.1 v)) v * wt (vertexLine hN (code G).2.1 v) (σ v) =
              ∑ x ∈ Finset.univ.filter (fun x => cls x = σ v), β x ^ degreeAt (code G).2.1 v := by
          intro v
          simp only [Function.comp_apply]
          first | rw [hphys.weight, vertexLine_fst] | (rw [hphys.weight]; dsimp only; rw [vertexLine_fst])
          refine Finset.sum_congr rfl fun x _ => ?_
          exact pow_mod_period (hphys.period x) _
        have he : κ' s ^ Fintype.card (OutPos (code G).2.1) *
            ∏ e : OutPos (code G).2.1, U (σ ((walkGraph hv hl).src e)) (σ ((walkGraph hv hl).dst e)) =
            ∏ e : OutPos (code G).2.1,
              Sc (σ ((walkGraph hv hl).src e)) (σ ((walkGraph hv hl).dst e)) := by
          rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun e _ => hphys.edge _ _
        rw [← Finset.prod_congr rfl fun v _ => hw v, Finset.prod_mul_distrib, ← he]
        ring
      rw [hL, hcardE, hR]

end SymPlGH.Evaluation.Ordinary.TypedRecord
