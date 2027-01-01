module

public import SymPlGH.Paper.Section13StepsFamilyRuleStrings

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemma 13.17 (several label wires)

Let `F` be a family of codes: label wires `L_s` with label sets `X s` and passages `cross s t` of `L_s`
through `L_t`, unitary, with `cross t s = (cross s t)⁻¹`, the Yang–Baxter relation among any three
of the wires, repetitions allowed, and each self-passage fixing the copying tensor (`CodeFamily`).

`family_rule`: there is one linear map `Φ` from the diagrams of the sets `X s` to the maps between
the strings of the same kinds that respects composition, juxtaposition and adjoints, carries the
copying tensors and the vectors `1_s` to themselves and the exchange of a factor of the kind `s` with
one of the kind `t` to `cross s t`; it is injective, preserves `tr(f^* g)`, so that a linear relation
holds among diagrams iff it holds among their images, and its values are linear combinations of
realisable maps if the generators and the passages are realisable (`FamRuleStatement`).

`family_rule_basis`: the same with the basis vectors of the labels in `S s` among the generators,
carried to themselves, if they are transparent for the passages of all the wires through `L_s`.

The proof is that of the paper: a linear relation among the values with the exchanges of formal
diagrams holds among their values with the passages, because `tr(f^* g)` is the same in both senses
(`famTrace_eq`), so that the map from the first values to the second ones is well defined.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsFamilyRule

open SymPlGH.Evaluation.Frames
open scoped Matrix ComplexOrder

variable {σ : Type} [DecidableEq σ] {X : σ → Type} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]

section Juxt

variable {u v u' v' : List σ}

theorem sjuxt_sum_left {ι : Type} (w : Finset ι) (A : ι → SMat X v u) (B : SMat X v' u') :
    sjuxt (∑ i ∈ w, A i) B = ∑ i ∈ w, sjuxt (A i) B := by
  ext y x
  simp [sjuxt, Matrix.sum_apply, Finset.sum_mul]

theorem sjuxt_sum_right {ι : Type} (w : Finset ι) (A : SMat X v u) (B : ι → SMat X v' u') :
    sjuxt A (∑ i ∈ w, B i) = ∑ i ∈ w, sjuxt A (B i) := by
  ext y x
  simp [sjuxt, Matrix.sum_apply, Finset.mul_sum]

theorem sjuxt_smul_left (c : ℂ) (A : SMat X v u) (B : SMat X v' u') :
    sjuxt (c • A) B = c • sjuxt A B := by
  ext y x
  simp [sjuxt, mul_assoc]

theorem sjuxt_smul_right (c : ℂ) (A : SMat X v u) (B : SMat X v' u') :
    sjuxt A (c • B) = c • sjuxt A B := by
  ext y x
  simp [sjuxt, mul_left_comm]

theorem sjuxt_conjTranspose (A : SMat X v u) (B : SMat X v' u') :
    (sjuxt A B)ᴴ = sjuxt Aᴴ Bᴴ := by
  ext y x
  simp [sjuxt, Matrix.conjTranspose_apply, mul_comm]

theorem spass_conjTranspose (s t : σ) (P : Matrix (X t × X s) (X s × X t) ℂ) :
    (spass X s t P)ᴴ = spass X t s Pᴴ := by
  ext y x
  rfl

theorem sexch_conjTranspose (s t : σ) : (sexch X s t)ᴴ = sexch X t s := by
  ext y x
  simp only [sexch, Matrix.conjTranspose_apply, Matrix.of_apply]
  by_cases h : x.1 = y.2 ∧ x.2 = y.1
  · rw [if_pos h, if_pos ⟨h.2.symm, h.1.symm⟩, star_one]
  · rw [if_neg h, if_neg (fun h' => h ⟨h'.2.symm, h'.1.symm⟩), star_zero]

end Juxt

section Adj

variable {S : ∀ s, Set (X s)}

/-- The adjoint of a generator. -/
def FamGen.adj : {u v : List σ} → FamGen X S u v → FamGen X S v u
  | _, _, .cp s => .cpAdj s
  | _, _, .cpAdj s => .cp s
  | _, _, .ones s => .onesAdj s
  | _, _, .onesAdj s => .ones s
  | _, _, .swap s t => .swap t s
  | _, _, .basis s a ha => .basisAdj s a ha
  | _, _, .basisAdj s a ha => .basis s a ha

/-- The adjoint of a formal diagram, generator by generator. -/
def WireDiagram.adj : {u v : List σ} → WireDiagram X S u v → WireDiagram X S v u
  | _, _, .id u => .id u
  | _, _, .gen g => .gen g.adj
  | _, _, .comp f g => .comp (WireDiagram.adj g) (WireDiagram.adj f)
  | _, _, .tensor f g => .tensor (WireDiagram.adj f) (WireDiagram.adj g)

variable {P : ∀ s t, Matrix (X t × X s) (X s × X t) ℂ}

theorem famGenVal_adj (hadj : ∀ s t, (spass X s t (P s t))ᴴ = spass X t s (P t s)) {u v : List σ}
    (g : FamGen X S u v) : famGenVal P g.adj = (famGenVal P g)ᴴ := by
  cases g with
  | swap s t => exact (hadj s t).symm
  | _ => simp [famGenVal, FamGen.adj]

theorem WireDiagram.eval_adj (hadj : ∀ s t, (spass X s t (P s t))ᴴ = spass X t s (P t s)) :
    ∀ {u v : List σ} (t : WireDiagram X S u v), t.adj.eval P = (t.eval P)ᴴ
  | _, _, .id u => by simp [WireDiagram.adj, WireDiagram.eval]
  | _, _, .gen g => by
    simp only [WireDiagram.adj, WireDiagram.eval]; exact famGenVal_adj hadj g
  | _, _, .comp f g => by
    simp only [WireDiagram.adj, WireDiagram.eval, Matrix.conjTranspose_mul,
      WireDiagram.eval_adj hadj f, WireDiagram.eval_adj hadj g]
  | _, _, .tensor f g => by
    simp only [WireDiagram.adj, WireDiagram.eval, sjuxt_conjTranspose, WireDiagram.eval_adj hadj f,
      WireDiagram.eval_adj hadj g]

theorem sexch_adj (s t : σ) : (spass X s t (sexch X s t))ᴴ = spass X t s (sexch X t s) := by
  rw [spass_conjTranspose, sexch_conjTranspose]

end Adj

section Comb

variable (S : ∀ s, Set (X s))

/-- The value of a linear combination of formal diagrams, with `P s t` for the exchange of the kinds
`s, t`. -/
def famComb (P : ∀ s t, Matrix (X t × X s) (X s × X t) ℂ) (u v : List σ) :
    (WireDiagram X S u v →₀ ℂ) →ₗ[ℂ] SMat X v u :=
  Finsupp.linearCombination ℂ fun t : WireDiagram X S u v => t.eval P

variable {S}

theorem famDiagrams_eq_range (u v : List σ) :
    famDiagrams X S u v = LinearMap.range (famComb S (sexch X) u v) :=
  (Finsupp.range_linearCombination ℂ).symm

theorem eval_mem_famDiagrams {u v : List σ} (t : WireDiagram X S u v) :
    t.eval (sexch X) ∈ famDiagrams X S u v :=
  Submodule.subset_span ⟨t, rfl⟩

theorem famComb_mem {u v : List σ} (c : WireDiagram X S u v →₀ ℂ) :
    famComb S (sexch X) u v c ∈ famDiagrams X S u v := by
  rw [famDiagrams_eq_range]; exact ⟨c, rfl⟩

theorem exists_famComb {u v : List σ} {A : SMat X v u} (hA : A ∈ famDiagrams X S u v) :
    ∃ c, famComb S (sexch X) u v c = A := by
  rw [famDiagrams_eq_range] at hA; exact hA

theorem famComb_apply (P : ∀ s t, Matrix (X t × X s) (X s × X t) ℂ) {u v : List σ}
    (c : WireDiagram X S u v →₀ ℂ) : famComb S P u v c = ∑ t ∈ c.support, c t • t.eval P := by
  simp [famComb, Finsupp.linearCombination_apply, Finsupp.sum]

theorem famComb_single' (P : ∀ s t, Matrix (X t × X s) (X s × X t) ℂ) {u v : List σ}
    (t : WireDiagram X S u v) (a : ℂ) : famComb S P u v (Finsupp.single t a) = a • t.eval P := by
  simp [famComb]

variable {P : ∀ s t, Matrix (X t × X s) (X s × X t) ℂ}
  (htrace : ∀ {u v : List σ} (t t' : WireDiagram X S u v),
    ((t.eval P)ᴴ * t'.eval P).trace = ((t.eval (sexch X))ᴴ * t'.eval (sexch X)).trace)

include htrace in
theorem famComb_trace {u v : List σ} (c d : WireDiagram X S u v →₀ ℂ) :
    ((famComb S P u v c)ᴴ * famComb S P u v d).trace =
      ((famComb S (sexch X) u v c)ᴴ * famComb S (sexch X) u v d).trace := by
  simp only [famComb_apply, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Matrix.sum_mul,
    Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul]
  refine Finset.sum_congr rfl fun t _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun t' _ => ?_
  rw [htrace]

include htrace in
theorem famComb_eq_zero_iff {u v : List σ} (c : WireDiagram X S u v →₀ ℂ) :
    famComb S (sexch X) u v c = 0 ↔ famComb S P u v c = 0 := by
  rw [← Matrix.trace_conjTranspose_mul_self_eq_zero_iff, ← famComb_trace htrace c c,
    Matrix.trace_conjTranspose_mul_self_eq_zero_iff]

include htrace in
theorem ker_famComb (u v : List σ) :
    LinearMap.ker (famComb S (sexch X) u v) = LinearMap.ker (famComb S P u v) := by
  ext c; simp only [LinearMap.mem_ker]; exact famComb_eq_zero_iff htrace c

/-- **The rule**: the linear map from the diagrams that sends the value with the exchanges of a formal
diagram to its value with the passages. -/
def famRule (u v : List σ) : famDiagrams X S u v →ₗ[ℂ] SMat X v u :=
  ((LinearMap.ker (famComb S (sexch X) u v)).liftQ (famComb S P u v)
      (ker_famComb htrace u v).le) ∘ₗ
    (famComb S (sexch X) u v).quotKerEquivRange.symm.toLinearMap ∘ₗ
      (LinearEquiv.ofEq _ _ (famDiagrams_eq_range u v)).toLinearMap

theorem famRule_comb {u v : List σ} (c : WireDiagram X S u v →₀ ℂ) :
    famRule htrace u v ⟨famComb S (sexch X) u v c, famComb_mem c⟩ = famComb S P u v c := by
  simp only [famRule, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe]
  rw [show (LinearEquiv.ofEq _ _ (famDiagrams_eq_range u v))
      ⟨famComb S (sexch X) u v c, famComb_mem c⟩ =
      ⟨famComb S (sexch X) u v c, LinearMap.mem_range_self _ c⟩ from rfl,
    LinearMap.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply, Submodule.liftQ_apply]

theorem famRule_eval {u v : List σ} (t : WireDiagram X S u v) (h : t.eval (sexch X) ∈ famDiagrams X S u v) :
    famRule htrace u v ⟨t.eval (sexch X), h⟩ = t.eval P := by
  have := famRule_comb htrace (Finsupp.single t 1)
  simp only [famComb_single', one_smul] at this
  exact this

theorem famRule_mem_eq {u v : List σ} (A : famDiagrams X S u v) :
    ∃ c, A = ⟨famComb S (sexch X) u v c, famComb_mem c⟩ := by
  obtain ⟨c, hc⟩ := exists_famComb A.2
  exact ⟨c, Subtype.ext hc.symm⟩

end Comb

section Algebra

variable {S : ∀ s, Set (X s)}

/-- The linear combination of the composites. -/
def famCombMul {u v w : List σ} (c : WireDiagram X S v w →₀ ℂ) (d : WireDiagram X S u v →₀ ℂ) :
    WireDiagram X S u w →₀ ℂ :=
  c.sum fun t a => d.sum fun t' b => Finsupp.single (WireDiagram.comp t' t) (a * b)

/-- The linear combination of the juxtapositions. -/
def famCombJuxt {u v u' v' : List σ} (c : WireDiagram X S u v →₀ ℂ) (d : WireDiagram X S u' v' →₀ ℂ) :
    WireDiagram X S (u ++ u') (v ++ v') →₀ ℂ :=
  c.sum fun t a => d.sum fun t' b => Finsupp.single (WireDiagram.tensor t t') (a * b)

/-- The linear combination of the adjoints. -/
def famCombAdj {u v : List σ} (c : WireDiagram X S u v →₀ ℂ) : WireDiagram X S v u →₀ ℂ :=
  c.sum fun t a => Finsupp.single t.adj (star a)

variable (P : ∀ s t, Matrix (X t × X s) (X s × X t) ℂ)

theorem famComb_mul {u v w : List σ} (c : WireDiagram X S v w →₀ ℂ) (d : WireDiagram X S u v →₀ ℂ) :
    famComb S P u w (famCombMul c d) = famComb S P v w c * famComb S P u v d := by
  simp only [famCombMul, map_finsuppSum, famComb_single', WireDiagram.eval]
  rw [famComb_apply P c, famComb_apply P d]
  simp only [Finsupp.sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ => ?_
  rw [mul_comm]

theorem famComb_juxt {u v u' v' : List σ} (c : WireDiagram X S u v →₀ ℂ)
    (d : WireDiagram X S u' v' →₀ ℂ) :
    famComb S P (u ++ u') (v ++ v') (famCombJuxt c d) = sjuxt (famComb S P u v c) (famComb S P u' v' d) := by
  simp only [famCombJuxt, map_finsuppSum, famComb_single', WireDiagram.eval]
  rw [famComb_apply P c, famComb_apply P d, sjuxt_sum_left]
  simp only [Finsupp.sum, sjuxt_sum_right, sjuxt_smul_left, sjuxt_smul_right, smul_smul]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ => ?_
  rw [mul_comm]

theorem famComb_adj {P : ∀ s t, Matrix (X t × X s) (X s × X t) ℂ}
    (hadj : ∀ s t, (spass X s t (P s t))ᴴ = spass X t s (P t s)) {u v : List σ}
    (c : WireDiagram X S u v →₀ ℂ) : famComb S P v u (famCombAdj c) = (famComb S P u v c)ᴴ := by
  simp only [famCombAdj, map_finsuppSum, famComb_single', WireDiagram.eval_adj hadj]
  rw [famComb_apply P c, Matrix.conjTranspose_sum]
  simp only [Finsupp.sum, Matrix.conjTranspose_smul]

end Algebra

section Rule

variable {S : ∀ s, Set (X s)} {P : ∀ s t, Matrix (X t × X s) (X s × X t) ℂ}
  (htrace : ∀ {u v : List σ} (t t' : WireDiagram X S u v),
    ((t.eval P)ᴴ * t'.eval P).trace = ((t.eval (sexch X))ᴴ * t'.eval (sexch X)).trace)
  (hadj : ∀ s t, (spass X s t (P s t))ᴴ = spass X t s (P t s))

include hadj in
theorem famRule_isRule : FamIsRule X S P (famRule htrace) := by
  refine ⟨fun u h => ?_, fun A B h => ?_, fun A B h => ?_, fun A h => ?_, fun s h => ?_, fun s h => ?_,
    fun s t h => ?_, fun s a ha h => ?_⟩
  · exact famRule_eval htrace (WireDiagram.id u) h
  · obtain ⟨c, rfl⟩ := famRule_mem_eq A
    obtain ⟨d, rfl⟩ := famRule_mem_eq B
    calc _ = famRule htrace _ _ ⟨famComb S (sexch X) _ _ (famCombMul c d), famComb_mem _⟩ :=
          congrArg _ (Subtype.ext (famComb_mul _ c d).symm)
      _ = _ := by rw [famRule_comb, famRule_comb, famRule_comb, famComb_mul]
  · obtain ⟨c, rfl⟩ := famRule_mem_eq A
    obtain ⟨d, rfl⟩ := famRule_mem_eq B
    calc _ = famRule htrace _ _ ⟨famComb S (sexch X) _ _ (famCombJuxt c d), famComb_mem _⟩ :=
          congrArg _ (Subtype.ext (famComb_juxt _ c d).symm)
      _ = _ := by rw [famRule_comb, famRule_comb, famRule_comb, famComb_juxt]
  · obtain ⟨c, rfl⟩ := famRule_mem_eq A
    calc _ = famRule htrace _ _ ⟨famComb S (sexch X) _ _ (famCombAdj c), famComb_mem _⟩ :=
          congrArg _ (Subtype.ext (famComb_adj sexch_adj c).symm)
      _ = _ := by rw [famRule_comb, famRule_comb, famComb_adj hadj]
  · exact famRule_eval htrace (WireDiagram.gen (FamGen.cp s)) h
  · exact famRule_eval htrace (WireDiagram.gen (FamGen.ones s)) h
  · exact famRule_eval htrace (WireDiagram.gen (FamGen.swap s t)) h
  · exact famRule_eval htrace (WireDiagram.gen (FamGen.basis s a ha)) h

theorem FamIsRule.eval_eq {Ψ : ∀ u v : List σ, famDiagrams X S u v →ₗ[ℂ] SMat X v u}
    (hΨ : FamIsRule X S P Ψ) :
    ∀ {u v : List σ} (t : WireDiagram X S u v),
      Ψ u v ⟨t.eval (sexch X), eval_mem_famDiagrams t⟩ = t.eval P
  | _, _, .id u => hΨ.one u _
  | _, _, .gen g => by
    cases g with
    | cp s => exact hΨ.copy s _
    | ones s => exact hΨ.ones s _
    | swap s t => exact hΨ.exchange s t _
    | basis s a ha => exact hΨ.basis s a ha _
    | cpAdj s =>
      have hc := hΨ.copy s (eval_mem_famDiagrams (WireDiagram.gen (FamGen.cp (S := S) s)))
      have := hΨ.adjoint ⟨scp X s, eval_mem_famDiagrams (WireDiagram.gen (FamGen.cp (S := S) s))⟩
        (eval_mem_famDiagrams (WireDiagram.gen (FamGen.cpAdj (S := S) s)))
      exact this.trans (congrArg Matrix.conjTranspose hc)
    | onesAdj s =>
      have hc := hΨ.ones s (eval_mem_famDiagrams (WireDiagram.gen (FamGen.ones (S := S) s)))
      have := hΨ.adjoint ⟨sones X s, eval_mem_famDiagrams (WireDiagram.gen (FamGen.ones (S := S) s))⟩
        (eval_mem_famDiagrams (WireDiagram.gen (FamGen.onesAdj (S := S) s)))
      exact this.trans (congrArg Matrix.conjTranspose hc)
    | basisAdj s a ha =>
      have hc := hΨ.basis s a ha (eval_mem_famDiagrams (WireDiagram.gen (FamGen.basis s a ha)))
      have := hΨ.adjoint ⟨sbasis X s a, eval_mem_famDiagrams (WireDiagram.gen (FamGen.basis s a ha))⟩
        (eval_mem_famDiagrams (WireDiagram.gen (FamGen.basisAdj s a ha)))
      exact this.trans (congrArg Matrix.conjTranspose hc)
  | _, _, .comp f g => by
    have := hΨ.mul ⟨g.eval (sexch X), eval_mem_famDiagrams g⟩ ⟨f.eval (sexch X), eval_mem_famDiagrams f⟩
      (eval_mem_famDiagrams (WireDiagram.comp f g))
    rw [FamIsRule.eval_eq hΨ g, FamIsRule.eval_eq hΨ f] at this
    exact this
  | _, _, .tensor f g => by
    have := hΨ.juxt ⟨f.eval (sexch X), eval_mem_famDiagrams f⟩ ⟨g.eval (sexch X), eval_mem_famDiagrams g⟩
      (eval_mem_famDiagrams (WireDiagram.tensor f g))
    rw [FamIsRule.eval_eq hΨ f, FamIsRule.eval_eq hΨ g] at this
    exact this

/-- **Uniqueness.** -/
theorem FamIsRule.eq_famRule {Ψ : ∀ u v : List σ, famDiagrams X S u v →ₗ[ℂ] SMat X v u}
    (hΨ : FamIsRule X S P Ψ) : Ψ = famRule htrace := by
  funext u v
  refine LinearMap.ext fun A => ?_
  obtain ⟨c, hc⟩ := exists_famComb A.2
  have hA : A = ∑ t ∈ c.support, c t •
      (⟨t.eval (sexch X), eval_mem_famDiagrams t⟩ : famDiagrams X S u v) := by
    apply Subtype.ext
    rw [← hc, famComb_apply, Submodule.coe_sum]
    simp
  have hA' : A = ⟨famComb S (sexch X) u v c, famComb_mem c⟩ := Subtype.ext hc.symm
  rw [hA', famRule_comb, ← hA', hA, map_sum, famComb_apply]
  simp only [map_smul, FamIsRule.eval_eq hΨ]

theorem famRule_injective (u v : List σ) : Function.Injective (famRule htrace u v) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro A hA
  obtain ⟨c, rfl⟩ := famRule_mem_eq A
  rw [famRule_comb] at hA
  exact Subtype.ext ((famComb_eq_zero_iff htrace c).mpr hA)

theorem famRule_trace {u v : List σ} (A B : famDiagrams X S u v) :
    ((famRule htrace u v A)ᴴ * famRule htrace u v B).trace =
      ((A : SMat X v u)ᴴ * (B : SMat X v u)).trace := by
  obtain ⟨c, rfl⟩ := famRule_mem_eq A
  obtain ⟨d, rfl⟩ := famRule_mem_eq B
  rw [famRule_comb, famRule_comb]
  exact famComb_trace htrace c d

theorem famRule_relation_iff {u v : List σ} {ι : Type} (w : Finset ι) (c : ι → ℂ)
    (A : ι → famDiagrams X S u v) :
    ∑ i ∈ w, c i • (A i : SMat X v u) = 0 ↔ ∑ i ∈ w, c i • famRule htrace u v (A i) = 0 := by
  have e : ∑ i ∈ w, c i • famRule htrace u v (A i) = famRule htrace u v (∑ i ∈ w, c i • A i) := by
    rw [map_sum]; simp only [map_smul]
  rw [e, ← map_zero (famRule htrace u v), (famRule_injective htrace u v).eq_iff, Subtype.ext_iff,
    Submodule.coe_sum]
  simp

theorem FamRealisable.eval_mem (R : FamRealisable X) (hcp : ∀ s, R.mem (scp X s))
    (hones : ∀ s, R.mem (sones X s)) (hP : ∀ s t, R.mem (spass X s t (P s t)))
    (hbasis : ∀ s, ∀ a ∈ S s, R.mem (sbasis X s a)) :
    ∀ {u v : List σ} (t : WireDiagram X S u v), R.mem (t.eval P)
  | _, _, .id u => R.one_mem u
  | _, _, .gen g => by
    cases g with
    | cp s => exact hcp s
    | cpAdj s => exact R.adjoint_mem (hcp s)
    | ones s => exact hones s
    | onesAdj s => exact R.adjoint_mem (hones s)
    | swap s t => exact hP s t
    | basis s a ha => exact hbasis s a ha
    | basisAdj s a ha => exact R.adjoint_mem (hbasis s a ha)
  | _, _, .comp f g => R.mul_mem (FamRealisable.eval_mem R hcp hones hP hbasis g)
      (FamRealisable.eval_mem R hcp hones hP hbasis f)
  | _, _, .tensor f g => R.juxt_mem (FamRealisable.eval_mem R hcp hones hP hbasis f)
      (FamRealisable.eval_mem R hcp hones hP hbasis g)

theorem famRule_mem_span (R : FamRealisable X) (hcp : ∀ s, R.mem (scp X s))
    (hones : ∀ s, R.mem (sones X s)) (hP : ∀ s t, R.mem (spass X s t (P s t)))
    (hbasis : ∀ s, ∀ a ∈ S s, R.mem (sbasis X s a)) {u v : List σ} (A : famDiagrams X S u v) :
    famRule htrace u v A ∈ Submodule.span ℂ {M : SMat X v u | R.mem M} := by
  obtain ⟨c, rfl⟩ := famRule_mem_eq A
  rw [famRule_comb, famComb_apply]
  exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _
    (Submodule.subset_span (FamRealisable.eval_mem R hcp hones hP hbasis t))

include htrace hadj in
/-- The statement of Lemma 13.17 holds for passages whose trace form agrees with that of the
exchanges and whose adjoints are the opposite passages. -/
theorem famRuleStatement_of_trace : FamRuleStatement X S P :=
  ⟨famRule htrace, famRule_isRule htrace hadj, fun _ hΨ => FamIsRule.eq_famRule htrace hΨ,
    famRule_injective htrace, fun _ _ A B => famRule_trace htrace A B,
    fun _ _ _ w c A => famRule_relation_iff htrace w c A,
    fun R hcp hones hP hbasis _ _ A => famRule_mem_span htrace R hcp hones hP hbasis A⟩

end Rule

section Family

variable {σ : Type} [DecidableEq σ] [Fintype σ] (F : CodeFamily σ)

theorem cross_adj (s t : σ) : (spass F.X s t (F.cross s t))ᴴ = spass F.X t s (F.cross t s) := by
  rw [spass_conjTranspose, F.opposite s t]

/-- **Lemma 13.17 with basis vectors**: the rule of a family of label wires, with the basis vectors
of the labels in `S s` among the generators, if they are transparent for the passages of all the
wires through `L_s`. -/
theorem family_rule_basis (S : ∀ s, Set (F.X s))
    (htr : ∀ s, ∀ a ∈ S s, ∀ t (y : F.X s × F.X t) (x : F.X t),
      F.cross t s y (x, a) = if y = (a, x) then 1 else 0) :
    FamRuleStatement F.X S F.cross :=
  famRuleStatement_of_trace (fun t t' => famTrace_eq F S htr t t') (cross_adj F)

/-- **Lemma 13.17 (several label wires).** -/
theorem family_rule : FamRuleStatement F.X (fun _ => ∅) F.cross :=
  family_rule_basis F (fun _ => ∅) fun _ _ ha => absurd ha (Set.notMem_empty _)

end Family

end SymPlGH.Paper.StepsFamilyRule
