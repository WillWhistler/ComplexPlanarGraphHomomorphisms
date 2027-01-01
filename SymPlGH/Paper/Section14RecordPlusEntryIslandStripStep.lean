module

public import SymPlGH.Paper.Section14RecordPlusEntryIslandStrip

/-!
# The strip step of the island comparison on halves (Lemma 14.37, Section 14.10)

The half of a map read through the identification inside a rail of a given value (`railHalf`) is the half of the map
after the identification wrapped in any plain rail of that value (`halfU_wrapE_cp`). The enlarged strip followed by an
enlarged child between the identities of `Y` and `Yᵛ`, the child matching a tree inside the rail of its string, matches
the crossing of the colour wire with `Y` followed by the tree inside the rail of `Y U Yᵛ` (`halfU_strip_step`): the
index identity is `strip_core`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open Matrix SymPlGH.Evaluation.Odd.Record
open scoped BigOperators Kronecker

variable {n : ℕ} {S : CouponSignature n}

/-- The first part of the index of a word `X M W`. -/
abbrev triL (X M W : List (Fin n)) {dim : Fin n → ℕ} (m : WordIdx dim (X ++ (M ++ W))) : WordIdx dim X :=
  (appendEquiv dim X (M ++ W) m).1

/-- The middle part of the index of a word `X M W`. -/
abbrev triM (X M W : List (Fin n)) {dim : Fin n → ℕ} (m : WordIdx dim (X ++ (M ++ W))) : WordIdx dim M :=
  (appendEquiv dim M W (appendEquiv dim X (M ++ W) m).2).1

/-- The last part of the index of a word `X M W`. -/
abbrev triR (X M W : List (Fin n)) {dim : Fin n → ℕ} (m : WordIdx dim (X ++ (M ++ W))) : WordIdx dim W :=
  (appendEquiv dim M W (appendEquiv dim X (M ++ W) m).2).2

/-- The index of a word `X M W` from its three parts. -/
abbrev triMk (X M W : List (Fin n)) {dim : Fin n → ℕ} (x : WordIdx dim X) (m : WordIdx dim M) (w : WordIdx dim W) :
    WordIdx dim (X ++ (M ++ W)) :=
  (appendEquiv dim X (M ++ W)).symm (x, (appendEquiv dim M W).symm (m, w))

theorem sum_tri {K : Type} [AddCommMonoid K] (X M W : List (Fin n)) {dim : Fin n → ℕ}
    (f : WordIdx dim (X ++ (M ++ W)) → K) : ∑ m, f m = ∑ x, ∑ y, ∑ w, f (triMk X M W x y w) := by
  rw [← Equiv.sum_comp (appendEquiv dim X (M ++ W)).symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Equiv.sum_comp (appendEquiv dim M W).symm, Fintype.sum_prod_type]

theorem sum_enl {K : Type} [AddCommMonoid K] (b₁ b₂ b₃ : Fin n) {dim : Fin n → ℕ}
    (f : WordIdx dim [b₁, b₂, b₃] → K) : ∑ m, f m = ∑ x, ∑ y, ∑ w, f (triMk [b₁] [b₂] [b₃] x y w) :=
  sum_tri [b₁] [b₂] [b₃] f

section StripStep

variable {𝕜 : Type} [CommRing 𝕜] {Λ : Type} [Fintype Λ] [DecidableEq Λ]
  {H : Type} [Group H] {G : Type} [Fintype G] {d : ℕ}
variable {A : RegAlgebra Λ 𝕜} {dim : Fin n → ℕ} {σ : Fin n → H}
  {P : H → ∀ a, RefPassage Λ (Fin (dim a)) 𝕜}
  {mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) 𝕜}
  {Pi : H → G → Matrix (Λ × Λ) (Λ × Λ) 𝕜} {readers : Fin n → ℕ}
  {Θ : H → ∀ a, Fin (readers a) → Matrix (Λ × WordIdx dim [a]) (Λ × WordIdx dim [a]) 𝕜}
  {code : G ↪ Fin d} {hr : ∀ a, readers a ≤ d}

variable (σ P) in
/-- **The half of a map wrapped in a rail, read through the identification**: for a rail with the value `R` on
`Aᵛ U A → U`, the identification with the value `cpv` and the half `Hf` of a map `A → U`, the value of the rail after
the chain of the inverse passage of `Aᵛ`, the half after the identification, and the inverse passage of `A`; this is the
half of the map after the identification wrapped in any plain rail of the value `R` (`halfU_wrapE_cp`). -/
def railHalf (aV a : Fin n) {U : List (Fin n)} (R : WordIdx dim U → WordIdx dim ([aV] ++ (U ++ [a])) → 𝕜)
    (cpv : Matrix (WordIdx dim [a]) (WordIdx dim [aV]) 𝕜) (ρ : H)
    (Hf : Matrix (Λ × WordIdx dim U) (WordIdx dim [a] × Λ) 𝕜) :
    Matrix (Λ × WordIdx dim U) (WordIdx dim ([aV] ++ ([aV] ++ [a])) × Λ) 𝕜 :=
  Matrix.of fun p q => ∑ x, R p.2 x * ∑ s, ∑ t,
    (wordPassageAt σ P [aV] (leftLift σ [aV] (leftLift σ (U ++ [a]) ρ))).cinv (p.1, triL [aV] U [a] x)
      (railLegV aV a q.1, s) *
    ((∑ c, Hf (s, triM [aV] U [a] x) (c, t) * cpv c (railLegC aV a q.1)) *
      (wordPassageAt σ P [a] (leftLift σ [a] ρ)).cinv (t, triR [aV] U [a] x) (railLegA aV a q.1, q.2))

/-- **The half of a map after the identification, wrapped in a plain rail**, is `railHalf` at the value of the rail. -/
theorem halfU_wrapE_cp (complete : ∀ t, ∑ g, Pi t g = 1) (readers_complete : ∀ l a, ∑ i, Θ l a i = 1) (ρ : H)
    (aV a : Fin n) {U : List (Fin n)} {J : Expr S ([aV] ++ (U ++ [a])) U} (hJ : PlainAt dim σ P mat J)
    (cp : Expr S [aV] [a]) (F : Expr S [a] U) {pF : List ℕ} (y : List (Fin d)) (bF : ∀ p ∈ pF, p < Expr.arity F)
    (ly : y.length = pF.length) :
    halfU A dim σ P mat Pi readers Θ code hr ρ (wrapE aV a J (Expr.comp cp F))
        (wrapMarks aV a (Expr.comp cp F) (cpMarks cp pF)) y =
      railHalf σ P aV a (Expr.value dim mat J) (Expr.value dim mat cp) ρ
        (halfU A dim σ P mat Pi readers Θ code hr (leftLift σ [a] ρ) F pF y) := by
  ext ⟨i, o⟩ ⟨z, j⟩
  have lca : y.length = (cpMarks cp pF).length := by rw [cpMarks_length, ly]
  rw [halfU_wrapE complete readers_complete _ aV a hJ (Expr.comp cp F) y (cpMarks_bound cp F bF) lca]
  simp only [cpMarks, halfU_comp_nil_left complete readers_complete, mul_kron_one_apply_sum, railHalf, Matrix.of_apply]

/-- The marks of a map between two identities. -/
def whiskerMarks (pF : List ℕ) (X : List (Fin n)) {a b : List (Fin n)} (F : Expr S a b) : List ℕ :=
  ([] : List ℕ).map (· + 1) ++ (pF.map (· + 1) ++ ([] : List ℕ).map (· + (1 + Expr.arity F))).map
    (· + (1 + Expr.arity (Expr.id (S := S) X)))

/-- The marks of an unmarked map followed by a marked one. -/
def nilCompMarks (pg : List ℕ) {u v : List (Fin n)} (f : Expr S u v) : List ℕ :=
  ([] : List ℕ).map (· + 1) ++ pg.map (· + (1 + Expr.arity f))

set_option maxHeartbeats 1000000 in
/-- **The strip step of the island comparison on halves**: the enlarged strip (`hsl`: the left rail crossing `Y` by
`D`, the bare strip, the right rail crossing `Yᵛ` by `D'`) after an enlarged child matching the tree `Fc` inside the rail
of value `Rc` matches the crossing `Xm` after the tree between the identities of `Y` and `Yᵛ`, inside the rail of value
`Rt`, when the crossings move the passages of the words past those of the rails (`hDl`, `hDr`), the rail of `Y Uc Yᵛ`
is that of `Uc` between the two crossings (`hJ`), and the bare strip after the identification is the identification
after the crossing (`hstrip`). -/
theorem halfU_strip_step (complete : ∀ t, ∑ g, Pi t g = 1) (readers_complete : ∀ l a, ∑ i, Θ l a i = 1)
    (aV a : Fin n) (hσv : σ aV = 1) (hσa : σ a = 1) {Uc Y Yv : List (Fin n)}
    (Fc : Expr S [a] Uc) {pc : List ℕ} {yc : List (Fin d)} (bc : ∀ p ∈ pc, p < Expr.arity Fc)
    (lc : yc.length = pc.length)
    (Ec : Expr S [aV, aV, a] Uc) {pc' : List ℕ} {yc' : List (Fin d)} (bc' : ∀ p ∈ pc', p < Expr.arity Ec)
    (lc' : yc'.length = pc'.length)
    (cp : Expr S [aV] [a]) (sl : Expr S [aV, aV, a] (Y ++ ([aV, aV, a] ++ Yv)))
    (Xm : Expr S [a] (Y ++ ([a] ++ Yv)))
    (Rc : WordIdx dim Uc → WordIdx dim ([aV] ++ (Uc ++ [a])) → 𝕜)
    (Rt : WordIdx dim (Y ++ (Uc ++ Yv)) → WordIdx dim ([aV] ++ ((Y ++ (Uc ++ Yv)) ++ [a])) → 𝕜)
    (D : WordIdx dim Y → WordIdx dim [aV] → WordIdx dim [aV] → WordIdx dim Y → 𝕜)
    (D' : WordIdx dim [a] → WordIdx dim Yv → WordIdx dim Yv → WordIdx dim [a] → 𝕜)
    (strip : WordIdx dim [aV] → WordIdx dim Y → WordIdx dim [aV] → WordIdx dim Yv → 𝕜)
    (hsl : ∀ m z, Expr.value dim mat sl m z = ∑ yi, ∑ yi',
      D (triL Y [aV, aV, a] Yv m) (railLegV aV a (triM Y [aV, aV, a] Yv m)) (railLegV aV a z) yi *
        strip (railLegC aV a z) yi (railLegC aV a (triM Y [aV, aV, a] Yv m)) yi' *
        D' (railLegA aV a (triM Y [aV, aV, a] Yv m)) (triR Y [aV, aV, a] Yv m) yi' (railLegA aV a z))
    (hJ : ∀ o X, Rt o X = ∑ xV, ∑ xA,
      D (triL Y Uc Yv o) xV (triL [aV] (Y ++ (Uc ++ Yv)) [a] X) (triL Y Uc Yv (triM [aV] (Y ++ (Uc ++ Yv)) [a] X)) *
        Rc (triM Y Uc Yv o) (triMk [aV] Uc [a] xV (triM Y Uc Yv (triM [aV] (Y ++ (Uc ++ Yv)) [a] X)) xA) *
        D' xA (triR Y Uc Yv o) (triR Y Uc Yv (triM [aV] (Y ++ (Uc ++ Yv)) [a] X)) (triR [aV] (Y ++ (Uc ++ Yv)) [a] X))
    (hstrip : ∀ zC yi c'' yi', ∑ c', strip zC yi c' yi' * Expr.value dim mat cp c'' c' =
      ∑ c₀, Expr.value dim mat Xm (triMk Y [a] Yv yi c'' yi') c₀ * Expr.value dim mat cp c₀ zC)
    (hDl : ∀ (l : H) (i : Λ) o₁ o₂ q₁ q₂ (s' : Λ), ∑ m₁, ∑ m₂,
      (∑ s, (wordPassageAt σ P Y (leftLift σ Y l)).cinv (i, o₁) (m₁, s) * (wordPassageAt σ P [aV] l).cinv (s, o₂) (m₂, s')) *
        D m₁ m₂ q₁ q₂ =
      ∑ a', ∑ b', D o₁ o₂ a' b' * ∑ s, (wordPassageAt σ P [aV] (leftLift σ Y l)).cinv (i, a') (q₁, s) *
        (wordPassageAt σ P Y (leftLift σ Y l)).cinv (s, b') (q₂, s'))
    (hDr : ∀ (l : H) (t' : Λ) o₁ o₂ q₁ q₂ (j : Λ), ∑ m₁, ∑ m₂,
      (∑ t, (wordPassageAt σ P [a] (leftLift σ Yv l)).cinv (t', o₁) (m₁, t) *
        (wordPassageAt σ P Yv (leftLift σ Yv l)).cinv (t, o₂) (m₂, j)) * D' m₁ m₂ q₁ q₂ =
      ∑ a', ∑ b', D' o₁ o₂ a' b' * ∑ t, (wordPassageAt σ P Yv (leftLift σ Yv l)).cinv (t', a') (q₁, t) *
        (wordPassageAt σ P [a] l).cinv (t, b') (q₂, j))
    (hI : ∀ ρ, halfU A dim σ P mat Pi readers Θ code hr ρ Ec pc' yc' =
      railHalf σ P aV a Rc (Expr.value dim mat cp) ρ (halfU A dim σ P mat Pi readers Θ code hr (leftLift σ [a] ρ) Fc pc yc))
    (ρ : H) :
    halfU A dim σ P mat Pi readers Θ code hr ρ (Expr.comp sl (Expr.tensor (Expr.id Y) (Expr.tensor Ec (Expr.id Yv))))
        (nilCompMarks (whiskerMarks pc' Y Ec) sl) yc' =
      railHalf σ P aV a Rt (Expr.value dim mat cp) ρ (halfU A dim σ P mat Pi readers Θ code hr (leftLift σ [a] ρ)
        (Expr.comp Xm (Expr.tensor (Expr.id Y) (Expr.tensor Fc (Expr.id Yv)))) (nilCompMarks (whiskerMarks pc Y Fc) Xm)
        yc) := by
  have hG : ∀ (l : H) {U : List (Fin n)} (F : Expr S [a] U) (pF : List ℕ) (yF : List (Fin d)),
      halfU A dim σ P mat Pi readers Θ code hr l (Expr.comp cp F) (cpMarks cp pF) yF =
        halfU A dim σ P mat Pi readers Θ code hr l F pF yF * (Expr.value dim mat cp ⊗ₖ (1 : Matrix Λ Λ 𝕜)) :=
    fun l U F pF yF => halfU_comp_nil_left complete readers_complete l cp F pF yF
  have bW : ∀ p ∈ whiskerMarks pc Y Fc, p < Expr.arity (Expr.tensor (Expr.id (S := S) Y) (Expr.tensor Fc (Expr.id Yv))) := by
    intro p hp
    simp only [whiskerMarks, List.map_nil, List.nil_append, List.append_nil, List.mem_map] at hp
    obtain ⟨p', ⟨q, hq, rfl⟩, rfl⟩ := hp
    have := bc q hq
    simp only [Expr.arity]
    omega
  have bX : ∀ p ∈ nilCompMarks (whiskerMarks pc Y Fc) Xm,
      p < Expr.arity (Expr.comp Xm (Expr.tensor (Expr.id (S := S) Y) (Expr.tensor Fc (Expr.id Yv)))) := by
    intro p hp
    simp only [nilCompMarks, List.map_nil, List.nil_append, List.mem_map] at hp
    obtain ⟨p', hp', rfl⟩ := hp
    have := bW p' hp'
    simp only [Expr.arity] at this ⊢
    omega
  have lX : yc.length = (cpMarks cp (nilCompMarks (whiskerMarks pc Y Fc) Xm)).length := by
    rw [cpMarks_length]; simp [nilCompMarks, whiskerMarks, lc]
  have lca : yc.length = (cpMarks cp pc).length := by rw [cpMarks_length, lc]
  ext ⟨i, o⟩ ⟨z, j⟩
  simp only [railHalf, Matrix.of_apply]
  simp only [nilCompMarks]
  simp only [halfU_comp_nil_left complete readers_complete, mul_kron_one_apply_sum]
  simp only [whiskerMarks, halfU_whisker complete readers_complete _ Y Yv Fc yc bc lc,
    halfU_whisker complete readers_complete _ Y Yv Ec yc' bc' lc', hI]
  simp only [railHalf, Matrix.of_apply]
  have hl1 : ∀ l, leftLift σ [a] l = l := fun l => by simp [leftLift, hσa]
  have hl2 : ∀ l, leftLift σ [aV] l = l := fun l => by simp [leftLift, hσv]
  simp (config := {maxSteps := 10000000}) only [leftLift_append, hl1, hl2]
  rw [sum_tri Y [aV, aV, a] Yv, sum_tri [aV] (Y ++ (Uc ++ Yv)) [a]]
  simp (config := {maxSteps := 10000000}) only [Equiv.apply_symm_apply]
  simp (config := {maxSteps := 10000000}) only [sum_tri [aV] Uc [a]]
  simp (config := {maxSteps := 10000000}) only [sum_tri Y [a] Yv]
  conv_lhs => enter [2, mY]; rw [sum_enl aV aV a]
  simp (config := {maxSteps := 10000000}) only [Equiv.apply_symm_apply]
  conv_rhs => enter [2, XV]; rw [sum_tri Y Uc Yv]
  simp (config := {maxSteps := 10000000}) only [triL, triM, triR, triMk, Equiv.apply_symm_apply]
  exact strip_core
    (fun i o m s => (wordPassageAt σ P Y (leftLift σ Y (leftLift σ Uc (leftLift σ Yv ρ)))).cinv (i, o) (m, s))
    (fun s o m s' => (wordPassageAt σ P [aV] (leftLift σ Uc (leftLift σ Yv ρ))).cinv (s, o) (m, s'))
    (fun s o m s' => (wordPassageAt σ P [aV] (leftLift σ Y (leftLift σ Uc (leftLift σ Yv ρ)))).cinv (s, o) (m, s'))
    (fun t o m t' => (wordPassageAt σ P [a] (leftLift σ Yv ρ)).cinv (t, o) (m, t'))
    (fun t o m t' => (wordPassageAt σ P [a] ρ).cinv (t, o) (m, t'))
    (fun t o m t' => (wordPassageAt σ P Yv (leftLift σ Yv ρ)).cinv (t, o) (m, t'))
    (fun s x c t => halfU A dim σ P mat Pi readers Θ code hr (leftLift σ Yv ρ) Fc pc yc (s, x) (c, t))
    (fun c c' => Expr.value dim mat cp c c')
    (fun xV xU xA => Rc ((appendEquiv dim Uc Yv) ((appendEquiv dim Y (Uc ++ Yv)) o).2).1
      (triMk [aV] Uc [a] xV xU xA))
    D D' strip (fun yi c yi' c₀ => Expr.value dim mat Xm (triMk Y [a] Yv yi c yi') c₀)
    (fun XV XY XU XYd XA => Rt o (triMk [aV] (Y ++ (Uc ++ Yv)) [a] XV (triMk Y Uc Yv XY XU XYd) XA))
    (fun mY mV mC mA mYv => Expr.value dim mat sl (triMk Y [aV, aV, a] Yv mY (triMk [aV] [aV] [a] mV mC mA) mYv) z)
    i _ _ _ _ _ j
    (fun o₁ o₂ q₁ q₂ s' => hDl (leftLift σ Uc (leftLift σ Yv ρ)) i o₁ o₂ q₁ q₂ s')
    (fun t' o₁ o₂ q₁ q₂ => hDr ρ t' o₁ o₂ q₁ q₂ j)
    (fun mY mV mC mA mYv => by rw [hsl]; simp only [triL, triM, triR, triMk, railLegV, railLegC, railLegA, Equiv.apply_symm_apply])
    (fun XV XY XU XYd XA => by rw [hJ]; simp only [triL, triM, triR, triMk, Equiv.apply_symm_apply])
    (fun yi c'' yi' => hstrip _ yi c'' yi')

end StripStep

end SymPlGH.Paper.Section14Record
