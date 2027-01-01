module

public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerLayers

/-!
# Values of compiled layers on class product vectors

Theorem 17.23 (the compiled diagram in class coordinates: every role except the
edge coupon is class-diagonal), Lemma 17.9.

Class coordinates (`ClassCoords`) give for every sort letter `A`, `X`, `Xᵛ` and class `C` a vector
of its physical space, and for every line its unit vector. A word with a list of classes, one per
sort letter, has the product vector `wordVec` (lines take no class). The value of a layer beside
identities sends product vectors to product vectors when its operation does (`value_layerExpr`).
The run of layers on vectors (`runVec`) follows the build of the expression (`runVec_of_build`).
The role laws (`RoleLaws`) are the values of the coupons of the roles on product vectors.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement
open scoped Kronecker Matrix

variable {N : ℕ} {W : Type}

/-- The number of sort letters (`A`, `X`, `Xᵛ`) of a word. -/
def sortCount : List (CompiledLetter N) → ℕ
  | [] => 0
  | .line _ _ :: w => sortCount w
  | .even :: w => sortCount w + 1
  | .odd _ :: w => sortCount w + 1

/-- The sort count of a concatenation is the sum of the sort counts. -/
@[simp] theorem sortCount_append (u v : List (CompiledLetter N)) :
    sortCount (u ++ v) = sortCount u + sortCount v := by
  induction u with
  | nil => simp [sortCount]
  | cons a u ih => cases a <;> simp [sortCount, ih] <;> omega

/-- The classes left after a letter. -/
def restClasses {n : ℕ} : CompiledLetter N → List (Fin n) → List (Fin n)
  | .line _ _, cs => cs
  | .even, cs => cs.tail
  | .odd _, cs => cs.tail

section Coords

variable {L : ExactFieldPresentation} {T : TypedRecordTables L} (ρ : CompiledRoles T N W)
  {𝕜 : Type} [CommRing 𝕜] (dim : Fin T.letters → ℕ) (n : ℕ)

/-- **Class coordinates**: the vector of the class `C` on each sort letter, and the unit vector of
each line. -/
structure ClassCoords where
  /-- The vector of a class on a sort letter. -/
  sort : (a : CompiledLetter N) → Fin n → Fin (dim (ρ.letter a)) → 𝕜
  /-- The unit vector of a line. -/
  line : (ℓ : LineLetter N) → Fin (dim (ρ.letter (CompiledLetter.ofLine ℓ))) → 𝕜

variable {ρ dim n} (cc : ClassCoords ρ (𝕜 := 𝕜) dim n)

/-- The vector of a letter with the next classes. -/
def letterVec : (a : CompiledLetter N) → List (Fin n) → Fin (dim (ρ.letter a)) → 𝕜
  | .line r d, _ => cc.line (r, d)
  | .even, [] => 0
  | .even, C :: _ => cc.sort .even C
  | .odd _, [] => 0
  | .odd o, C :: _ => cc.sort (.odd o) C

/-- **The product vector of a word with classes**, on the coordinates of any list of letters of
the tables (it is meant for `w.map ρ.letter`). -/
def wordVec : List (CompiledLetter N) → (x : List (Fin T.letters)) → List (Fin n) →
    WordIdx dim x → 𝕜
  | [], [], _ => fun _ => 1
  | a :: w, b :: x, cs => fun i =>
      (if h : b = ρ.letter a then letterVec cc a cs (Fin.cast (congrArg dim h) i.1) else 0) *
        wordVec w x (restClasses a cs) i.2
  | [], _ :: _, _ => fun _ => 0
  | _ :: _, [], _ => fun _ => 0

/-- The class product vector of `a :: w` is the letter vector of `a` tensored with that of `w`. -/
theorem wordVec_cons (a : CompiledLetter N) (w : List (CompiledLetter N)) (x : List (Fin T.letters))
    (cs : List (Fin n)) (i : Fin (dim (ρ.letter a))) (j : WordIdx dim x) :
    wordVec cc (a :: w) (ρ.letter a :: x) cs (i, j) =
      letterVec cc a cs i * wordVec cc w x (restClasses a cs) j := by
  simp only [wordVec, ↓reduceDIte]
  rfl

/-- A finite combination of product vectors of one word. -/
def vecOf {ι : Type} [Fintype ι] (w : List (CompiledLetter N)) (F : ι → 𝕜 × List (Fin n))
    (x : List (Fin T.letters)) : WordIdx dim x → 𝕜 :=
  fun i => ∑ j, (F j).1 * wordVec cc w x (F j).2 i

/-- The remaining classes after `a` of a concatenation. -/
theorem restClasses_append (a : CompiledLetter N) (c c' : List (Fin n))
    (h : sortCount [a] ≤ c.length) : restClasses a (c ++ c') = restClasses a c ++ c' := by
  cases a with
  | line r d => rfl
  | even => cases c with
    | nil => simp [sortCount] at h
    | cons C c => rfl
  | odd o => cases c with
    | nil => simp [sortCount] at h
    | cons C c => rfl

/-- The number of classes remaining after `a`. -/
theorem length_restClasses (a : CompiledLetter N) (c : List (Fin n)) :
    (restClasses a c).length = c.length - sortCount [a] := by
  cases a <;> simp [restClasses, sortCount]

/-- **The product vector of a concatenation** splits along the coordinates of the concatenation. -/
theorem wordVec_append : ∀ (w₁ : List (CompiledLetter N)) (x₁ : List (Fin T.letters))
    (c₁ : List (Fin n)) (w₂ : List (CompiledLetter N)) (x₂ : List (Fin T.letters))
    (c₂ : List (Fin n)), x₁.length = w₁.length → c₁.length = sortCount w₁ →
    ∀ i, wordVec cc (w₁ ++ w₂) (x₁ ++ x₂) (c₁ ++ c₂) i =
      wordVec cc w₁ x₁ c₁ (appendEquiv dim x₁ x₂ i).1 *
        wordVec cc w₂ x₂ c₂ (appendEquiv dim x₁ x₂ i).2
  | [], [], c₁, w₂, x₂, c₂, _, hc, i => by
    have : c₁ = [] := List.length_eq_zero_iff.mp (by simpa [sortCount] using hc)
    subst this
    simp only [List.nil_append, wordVec, one_mul]
    rfl
  | [], _ :: _, _, _, _, _, hx, _, _ => by simp at hx
  | _ :: _, [], _, _, _, _, hx, _, _ => by simp at hx
  | a :: w₁, b :: x₁, c₁, w₂, x₂, c₂, hx, hc, i => by
    obtain ⟨i₁, i'⟩ := i
    have hsa : sortCount (a :: w₁) = sortCount [a] + sortCount w₁ := by
      rw [show a :: w₁ = [a] ++ w₁ from rfl, sortCount_append]
    have hle : sortCount [a] ≤ c₁.length := by omega
    have hrest : (restClasses a c₁).length = sortCount w₁ := by
      rw [length_restClasses]; omega
    change (if h : b = ρ.letter a then letterVec cc a (c₁ ++ c₂) (Fin.cast (congrArg dim h) i₁) else 0) *
        wordVec cc (w₁ ++ w₂) (x₁ ++ x₂) (restClasses a (c₁ ++ c₂)) i' =
      ((if h : b = ρ.letter a then letterVec cc a c₁ (Fin.cast (congrArg dim h) i₁) else 0) *
        wordVec cc w₁ x₁ (restClasses a c₁) (appendEquiv dim x₁ x₂ i').1) *
      wordVec cc w₂ x₂ c₂ (appendEquiv dim x₁ x₂ i').2
    rw [restClasses_append a c₁ c₂ hle,
      wordVec_append w₁ x₁ (restClasses a c₁) w₂ x₂ c₂ (by simpa using hx) hrest i']
    split_ifs with h
    · subst h
      cases a with
      | line r d => simp only [letterVec]; ring
      | even =>
        cases c₁ with
        | nil => simp [sortCount] at hle
        | cons C c₁ => simp only [List.cons_append, letterVec]; ring
      | odd o =>
        cases c₁ with
        | nil => simp [sortCount] at hle
        | cons C c₁ => simp only [List.cons_append, letterVec]; ring
    · ring

/-! ## Values on product vectors -/


omit cc in
/-- Transport of an expression along equalities of its words, on families of vectors. -/
theorem value_castExpr_mulVec (mat : ∀ k, Matrix (WordIdx dim (T.signature.output k))
      (WordIdx dim (T.signature.input k)) 𝕜)
    {u u' v v' : List (Fin T.letters)} (hu : u = u') (hv : v = v')
    (e : Expr T.signature u v) (F G : ∀ x : List (Fin T.letters), WordIdx dim x → 𝕜)
    (h : Expr.value dim mat e *ᵥ F u = G v) :
    Expr.value dim mat (castExpr hu hv e) *ᵥ F u' = G v' := by
  subst hu; subst hv; exact h

omit cc in
/-- The value of a tensor product on a product of vectors. -/
theorem value_tensor_mulVec (mat : ∀ k, Matrix (WordIdx dim (T.signature.output k))
      (WordIdx dim (T.signature.input k)) 𝕜)
    {u v u' v' : List (Fin T.letters)} (f : Expr T.signature u v) (g : Expr T.signature u' v')
    (x₁ : WordIdx dim u → 𝕜) (x₂ : WordIdx dim u' → 𝕜) :
    Expr.value dim mat (Expr.tensor f g) *ᵥ
        (fun i => x₁ (appendEquiv dim u u' i).1 * x₂ (appendEquiv dim u u' i).2) =
      fun j => (Expr.value dim mat f *ᵥ x₁) (appendEquiv dim v v' j).1 *
        (Expr.value dim mat g *ᵥ x₂) (appendEquiv dim v v' j).2 := by
  funext j
  simp only [Expr.value, Matrix.mulVec, dotProduct, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply]
  rw [← (appendEquiv dim u u').symm.sum_comp]
  simp only [Equiv.apply_symm_apply, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

end Coords

/-! ## Layers on product vectors -/

section Layers

variable {L : ExactFieldPresentation} {T : TypedRecordTables L} {ρ : CompiledRoles T N W}
  {𝕜 : Type} [CommRing 𝕜] {dim : Fin T.letters → ℕ} {n : ℕ} (cc : ClassCoords ρ (𝕜 := 𝕜) dim n)
  (mat : ∀ k, Matrix (WordIdx dim (T.signature.output k)) (WordIdx dim (T.signature.input k)) 𝕜)

omit cc in
/-- The value of an identity expression is the identity. -/
theorem value_id (w : List (Fin T.letters)) :
    Expr.value dim mat (Expr.id (S := T.signature) w) = 1 := rfl

/-- **A layer beside identities on product vectors**: when the operation sends the product vector
of its input classes to a combination of product vectors, the layer does so beside the classes of
the identities. -/
theorem value_layerExpr (l r : List (CompiledLetter N)) (op : LayerOp N W)
    (cl cs cr : List (Fin n)) (hl : cl.length = sortCount l) (hcs : cs.length = sortCount op.input)
    {ι : Type} [Fintype ι] (G : ι → 𝕜 × List (Fin n))
    (hG : ∀ j, (G j).2.length = sortCount (op.output ρ.words))
    (hop : Expr.value dim mat (opExpr ρ op) *ᵥ wordVec cc op.input (op.input.map ρ.letter) cs =
      vecOf cc (op.output ρ.words) G ((op.output ρ.words).map ρ.letter)) :
    Expr.value dim mat (layerExpr ρ l r op) *ᵥ
        wordVec cc (l ++ op.input ++ r) ((l ++ op.input ++ r).map ρ.letter) (cl ++ cs ++ cr) =
      vecOf cc (l ++ op.output ρ.words ++ r) (fun j => ((G j).1, cl ++ (G j).2 ++ cr))
        ((l ++ op.output ρ.words ++ r).map ρ.letter) := by
  unfold layerExpr
  refine value_castExpr_mulVec mat _ _ _
    (fun x => wordVec cc (l ++ op.input ++ r) x (cl ++ cs ++ cr))
    (fun x => vecOf cc (l ++ op.output ρ.words ++ r) (fun j => ((G j).1, cl ++ (G j).2 ++ cr)) x) ?_
  have h1 : wordVec cc (l ++ op.input ++ r)
      (l.map ρ.letter ++ op.input.map ρ.letter ++ r.map ρ.letter) (cl ++ cs ++ cr) =
      fun i => wordVec cc (l ++ op.input) (l.map ρ.letter ++ op.input.map ρ.letter) (cl ++ cs)
          (appendEquiv dim (l.map ρ.letter ++ op.input.map ρ.letter) (r.map ρ.letter) i).1 *
        wordVec cc r (r.map ρ.letter) cr
          (appendEquiv dim (l.map ρ.letter ++ op.input.map ρ.letter) (r.map ρ.letter) i).2 :=
    funext (wordVec_append cc _ _ _ _ _ _ (by simp) (by simp [hl, hcs]))
  have h2 : wordVec cc (l ++ op.input) (l.map ρ.letter ++ op.input.map ρ.letter) (cl ++ cs) =
      fun i => wordVec cc l (l.map ρ.letter) cl (appendEquiv dim (l.map ρ.letter) (op.input.map ρ.letter) i).1 *
        wordVec cc op.input (op.input.map ρ.letter) cs
          (appendEquiv dim (l.map ρ.letter) (op.input.map ρ.letter) i).2 :=
    funext (wordVec_append cc _ _ _ _ _ _ (by simp) hl)
  rw [h1, value_tensor_mulVec, h2, value_tensor_mulVec, value_id, value_id, Matrix.one_mulVec,
    Matrix.one_mulVec, hop]
  funext j
  simp only [vecOf]
  conv_rhs =>
    arg 2; ext t
    rw [wordVec_append cc _ _ _ _ _ _ (by simp) (by simp [hl, hG t]),
      wordVec_append cc _ _ _ _ _ _ (by simp) hl]
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  ring

omit cc in
/-- **A reader beside identities** is the identity. -/
theorem value_layerExpr_read (l r : List (CompiledLetter N)) (a : CompiledLetter N)
    (F : ∀ x : List (Fin T.letters), WordIdx dim x → 𝕜) :
    Expr.value dim mat (layerExpr ρ l r (.read a)) *ᵥ
        F ((l ++ (LayerOp.read a : LayerOp N W).input ++ r).map ρ.letter) =
      F ((l ++ (LayerOp.read a : LayerOp N W).output ρ.words ++ r).map ρ.letter) := by
  unfold layerExpr
  refine value_castExpr_mulVec mat _ _ _ F F ?_
  show Expr.value dim mat (Expr.tensor (Expr.tensor (Expr.id (l.map ρ.letter))
      (Expr.read (S := T.signature) (ρ.letter a))) (Expr.id (r.map ρ.letter))) *ᵥ
        F (l.map ρ.letter ++ [ρ.letter a] ++ r.map ρ.letter) =
      F (l.map ρ.letter ++ [ρ.letter a] ++ r.map ρ.letter)
  have : Expr.value dim mat (Expr.tensor (Expr.tensor (Expr.id (l.map ρ.letter))
      (Expr.read (S := T.signature) (ρ.letter a))) (Expr.id (r.map ρ.letter))) = 1 := by
    simp only [Expr.value, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]
  rw [this, Matrix.one_mulVec]

omit cc in
/-- **The run of layers on vectors**: each fitting layer multiplies by its value. -/
def runVec : (w : List (CompiledLetter N)) → (WordIdx dim (w.map ρ.letter) → 𝕜) →
    List (Layer N W) → Option (Σ w' : List (CompiledLetter N), WordIdx dim (w'.map ρ.letter) → 𝕜)
  | w, x, [] => some ⟨w, x⟩
  | w, x, ℓ :: rest =>
      if h : ℓ.Fits w then
        runVec (ℓ.apply ρ.words w) (Expr.value dim mat (castExpr
          (congrArg (List.map ρ.letter) (Layer.split_of_fits ℓ w h)) rfl
          (layerExpr ρ (w.take ℓ.pos) (w.drop (ℓ.pos + ℓ.op.input.length)) ℓ.op)) *ᵥ x) rest
      else none

omit cc in
/-- Running the layers `ℓ :: rest` on a vector runs `ℓ` and then `rest`. -/
theorem runVec_cons (w : List (CompiledLetter N)) (x : WordIdx dim (w.map ρ.letter) → 𝕜)
    (ℓ : Layer N W) (rest : List (Layer N W)) (h : ℓ.Fits w)
    (y : WordIdx dim ((ℓ.apply ρ.words w).map ρ.letter) → 𝕜)
    (hy : Expr.value dim mat (castExpr
          (congrArg (List.map ρ.letter) (Layer.split_of_fits ℓ w h)) rfl
          (layerExpr ρ (w.take ℓ.pos) (w.drop (ℓ.pos + ℓ.op.input.length)) ℓ.op)) *ᵥ x = y) :
    runVec mat w x (ℓ :: rest) = runVec mat (ℓ.apply ρ.words w) y rest := by
  rw [runVec]
  simp only [h, ↓reduceDIte]
  exact congrArg (fun z => runVec mat (ℓ.apply ρ.words w) z rest) hy

omit cc in
/-- Running a concatenation of layer lists on a vector runs the first and then the second. -/
theorem runVec_append : ∀ (w : List (CompiledLetter N)) (x : WordIdx dim (w.map ρ.letter) → 𝕜)
    (L₁ L₂ : List (Layer N W)),
    runVec mat w x (L₁ ++ L₂) = (runVec mat w x L₁).bind fun s => runVec mat s.1 s.2 L₂
  | w, x, [], L₂ => rfl
  | w, x, ℓ :: L₁, L₂ => by
    simp only [List.cons_append, runVec]
    split_ifs
    · exact runVec_append _ _ L₁ L₂
    · rfl

omit cc in
/-- Building a template from a failed start stays failed. -/
theorem foldl_buildStep_none (w₀ : List (CompiledLetter N)) :
    ∀ layers : List (Layer N W), layers.foldl (buildStep ρ w₀) none = none
  | [] => rfl
  | _ :: rest => foldl_buildStep_none w₀ rest

omit cc in
/-- **The run on vectors follows the build**: the built expression applied to a vector. -/
theorem runVec_of_build (w₀ : List (CompiledLetter N)) (x₀ : WordIdx dim (w₀.map ρ.letter) → 𝕜) :
    ∀ (layers : List (Layer N W)) (w : List (CompiledLetter N))
      (e : Expr T.signature (w₀.map ρ.letter) (w.map ρ.letter)) s,
      layers.foldl (buildStep ρ w₀) (some ⟨w, e⟩) = some s →
      runVec mat w (Expr.value dim mat e *ᵥ x₀) layers = some ⟨s.1, Expr.value dim mat s.2 *ᵥ x₀⟩
  | [], w, e, s, h => by
    simp only [List.foldl_nil, Option.some.injEq] at h
    subst h; rfl
  | ℓ :: rest, w, e, s, h => by
    simp only [List.foldl_cons, buildStep] at h
    simp only [runVec]
    split_ifs at h ⊢ with hf
    · rw [Matrix.mulVec_mulVec]
      exact runVec_of_build w₀ x₀ rest _ _ s h
    · rw [foldl_buildStep_none] at h; simp at h

/-- Readers leave the word. -/
theorem runLayers_reads_eq (words : W → List (LineLetter N)) : ∀ (Ls : List (Layer N W))
    (w w' : List (CompiledLetter N)), (∀ ℓ ∈ Ls, ∃ a, ℓ.op = .read a) →
    runLayers words w Ls = some w' → w' = w
  | [], w, w', _, h => by simp [runLayers] at h; exact h.symm
  | ℓ :: rest, w, w', hr, h => by
    simp only [runLayers] at h
    split_ifs at h with hf
    obtain ⟨a, ha⟩ := hr ℓ List.mem_cons_self
    have happ : ℓ.apply words w = w := by
      have := Layer.split_of_fits ℓ w hf
      simp only [Layer.apply]
      rw [ha] at this ⊢
      exact this
    rw [happ] at h
    exact runLayers_reads_eq words rest w w' (fun l hl => hr l (List.mem_cons_of_mem _ hl)) h

end Layers

end SymPlGH.Evaluation.Ordinary.TypedRecord
