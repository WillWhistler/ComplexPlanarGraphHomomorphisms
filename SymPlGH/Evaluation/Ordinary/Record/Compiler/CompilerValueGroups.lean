module

public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerValue
public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerRun

/-!
# The role laws and the values of groups

See Section 17. The role laws
(`RoleLaws`) are the values of the coupons of the roles on product vectors of classes: every role
except the edge coupon is class-diagonal, the edge coupon is the matrix `U`, the weights carry
`wt ℓ C` for the line `ℓ` they consume. A group (a role with its readers) sends a combination of
product vectors to a combination of product vectors (`runVec_guarded`, `runVec_plain`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement
open scoped Matrix

variable {N : ℕ} {W : Type}
  {L : ExactFieldPresentation} {T : TypedRecordTables L} {ρ : CompiledRoles T N W}
  {𝕜 : Type} [CommRing 𝕜] {dim : Fin T.letters → ℕ} {n : ℕ} (cc : ClassCoords ρ (𝕜 := 𝕜) dim n)
  (mat : ∀ k, Matrix (WordIdx dim (T.signature.output k)) (WordIdx dim (T.signature.input k)) 𝕜)

/-- The product vector of a word on its own coordinates. -/
abbrev wv (w : List (CompiledLetter N)) (cs : List (Fin n)) : WordIdx dim (w.map ρ.letter) → 𝕜 :=
  wordVec cc w (w.map ρ.letter) cs

/-- The value of the coupon of a role, its words transported to the words of the role. -/
abbrev roleValue (k : CompiledRole N W) :=
  Expr.value dim mat (opExpr ρ (.role k))

open CompiledLetter in
/-- **The role laws** (for Theorem 17.23): the values of the coupons of the roles on
product vectors of classes, with the edge matrix `U` and the weights `wt ℓ C` of the class `C`
at the line `ℓ`. -/
structure RoleLaws (U : Fin n → Fin n → 𝕜) (wt : LineLetter N → Fin n → 𝕜) : Prop where
  root : roleValue mat .root *ᵥ (fun _ => 1) = ∑ C, wv cc [even] [C]
  copy : ∀ C, roleValue mat .copy *ᵥ wv cc [even] [C] = wv cc [even, even] [C, C]
  counit : ∀ C, roleValue mat .counit *ᵥ wv cc [even] [C] = fun _ => 1
  split : ∀ o C, roleValue mat (.split o) *ᵥ wv cc [odd o] [C] = wv cc [odd o, even] [C, C]
  cup : ∀ o C, roleValue mat (.cup o) *ᵥ wv cc [even] [C] = wv cc [odd o, odd (!o)] [C, C]
  edge : ∀ o C, roleValue mat (.edge o) *ᵥ wv cc [odd o] [C] = ∑ D, U D C • wv cc [odd o] [D]
  cap : ∀ o C D, roleValue mat (.cap o) *ᵥ wv cc [odd o, odd (!o)] [C, D] =
    fun _ => if C = D then 1 else 0
  evenField : ∀ r C, roleValue mat (.evenField r) *ᵥ wv cc [line r false, even] [C] =
    wt (r, false) C • wv cc [even] [C]
  oddField : ∀ r o C, roleValue mat (.oddField r o) *ᵥ wv cc [line r (!o), even] [C] =
    wt (r, !o) C • wv cc [odd o] [C]
  oddLeaf : ∀ r o C, roleValue mat (.oddLeaf r o) *ᵥ wv cc [line r o, odd o] [C] =
    fun _ => wt (r, o) C
  exch : ∀ ℓ o C, roleValue mat (.exch ℓ o) *ᵥ wv cc [ofLine ℓ, odd o] [C] =
    wv cc [odd o, ofLine ℓ] [C]
  swap : ∀ ℓ ℓ', roleValue mat (.swap ℓ ℓ') *ᵥ wv cc [ofLine ℓ, ofLine ℓ'] [] =
    wv cc [ofLine ℓ', ofLine ℓ] []
  block : ∀ w C, roleValue mat (.block w) *ᵥ wv cc [even] [C] =
    wv cc ((ρ.words w).map ofLine ++ [even]) [C]

omit cc in
/-- A matrix applied to the vector of a family is the combination, with the family's coefficients,
    of its images of the class product vectors. -/
theorem mulVec_vecOf (cc : ClassCoords ρ (𝕜 := 𝕜) dim n) {x y : List (Fin T.letters)}
    (M : Matrix (WordIdx dim y) (WordIdx dim x) 𝕜) (w : List (CompiledLetter N))
    {ι : Type} [Fintype ι] (F : ι → 𝕜 × List (Fin n)) :
    M *ᵥ vecOf cc w F x = fun i => ∑ j, (F j).1 * (M *ᵥ wordVec cc w x (F j).2) i := by
  funext i
  simp only [vecOf, Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun t _ => ?_
  ring

/-- **Readers** leave a combination of product vectors. -/
theorem runVec_reads {ι : Type} [Fintype ι] (F : ι → 𝕜 × List (Fin n)) :
    ∀ (Ls : List (Layer N W)) (w w' : List (CompiledLetter N)), (∀ ℓ ∈ Ls, ∃ a, ℓ.op = .read a) →
    runLayers ρ.words w Ls = some w' →
    runVec mat w (vecOf cc w F (w.map ρ.letter)) Ls = some ⟨w, vecOf cc w F (w.map ρ.letter)⟩
  | [], w, w', _, _ => rfl
  | ℓ :: rest, w, w', hr, h => by
    obtain ⟨a, ha⟩ := hr ℓ List.mem_cons_self
    obtain ⟨p, op⟩ := ℓ
    simp only at ha
    subst ha
    simp only [runLayers] at h
    split_ifs at h with hf
    have happ : (⟨p, .read a⟩ : Layer N W).apply ρ.words w = w := by
      have := Layer.split_of_fits _ w hf
      simpa [Layer.apply, LayerOp.input, LayerOp.output] using this
    rw [runVec_cons mat w _ _ rest hf _ (value_castExpr_mulVec mat _ rfl _ (vecOf cc w F)
      (vecOf cc w F) (value_layerExpr_read mat _ _ a (vecOf cc w F)))]
    rw [happ] at h
    have := runVec_reads F rest w w' (fun l hl => hr l (List.mem_cons_of_mem _ hl)) h
    change runVec mat ((⟨p, .read a⟩ : Layer N W).apply ρ.words w)
      (vecOf cc w F (((⟨p, .read a⟩ : Layer N W).apply ρ.words w).map ρ.letter)) rest = _
    rw [happ]
    exact this

/-- A role beside identities on a combination of product vectors. -/
theorem value_layerExpr_role (Tl Dr : List (CompiledLetter N)) (k : CompiledRole N W)
    (Wc Wo : List (CompiledLetter N)) (hWc : Wc = Tl ++ (LayerOp.role k : LayerOp N W).input ++ Dr)
    (hWo : Wo = Tl ++ (LayerOp.role k : LayerOp N W).output ρ.words ++ Dr)
    {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → 𝕜) (cl cs cr : ι → List (Fin n))
    (hl : ∀ j, (cl j).length = sortCount Tl) (hcs : ∀ j, (cs j).length = sortCount k.input)
    (g : List (Fin n) → κ → 𝕜 × List (Fin n))
    (hg : ∀ j t, (g (cs j) t).2.length = sortCount (k.output ρ.words))
    (hlaw : ∀ j, roleValue mat k *ᵥ wv cc k.input (cs j) =
      vecOf cc (k.output ρ.words) (g (cs j)) ((k.output ρ.words).map ρ.letter)) :
    Expr.value dim mat (layerExpr ρ Tl Dr (.role k)) *ᵥ
        vecOf cc Wc (fun j => (a j, cl j ++ cs j ++ cr j))
          ((Tl ++ (LayerOp.role k : LayerOp N W).input ++ Dr).map ρ.letter) =
      vecOf cc Wo (fun p : ι × κ => (a p.1 * (g (cs p.1) p.2).1, cl p.1 ++ (g (cs p.1) p.2).2 ++ cr p.1))
          ((Tl ++ (LayerOp.role k : LayerOp N W).output ρ.words ++ Dr).map ρ.letter) := by
  subst hWc; subst hWo
  rw [mulVec_vecOf]
  funext i
  simp only
  rw [Finset.sum_congr rfl fun j _ => by
    rw [value_layerExpr cc mat Tl Dr (.role k) (cl j) (cs j) (cr j) (hl j) (hcs j) (g (cs j))
      (hg j) (hlaw j)]]
  simp only [vecOf, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun t _ => ?_
  ring

/-- **A role layer at the position of its input word** on a combination of product vectors. -/
theorem runVec_roleLayer (l r : List (CompiledLetter N)) (k : CompiledRole N W)
    {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → 𝕜) (cl cs cr : ι → List (Fin n))
    (hl : ∀ j, (cl j).length = sortCount l) (hcs : ∀ j, (cs j).length = sortCount k.input)
    (g : List (Fin n) → κ → 𝕜 × List (Fin n))
    (hg : ∀ j t, (g (cs j) t).2.length = sortCount (k.output ρ.words))
    (hlaw : ∀ j, roleValue mat k *ᵥ wv cc k.input (cs j) =
      vecOf cc (k.output ρ.words) (g (cs j)) ((k.output ρ.words).map ρ.letter)) :
    runVec mat (l ++ k.input ++ r)
        (vecOf cc (l ++ k.input ++ r) (fun j => (a j, cl j ++ cs j ++ cr j))
          ((l ++ k.input ++ r).map ρ.letter)) [⟨l.length, .role k⟩] =
      some ⟨l ++ k.output ρ.words ++ r, vecOf cc (l ++ k.output ρ.words ++ r)
        (fun p : ι × κ => (a p.1 * (g (cs p.1) p.2).1, cl p.1 ++ (g (cs p.1) p.2).2 ++ cr p.1))
        ((l ++ k.output ρ.words ++ r).map ρ.letter)⟩ := by
  have hfit : (⟨l.length, .role k⟩ : Layer N W).Fits (l ++ k.input ++ r) := by
    refine ⟨by simp [LayerOp.input], ?_⟩
    simp [LayerOp.input]
  have hT : (l ++ k.input ++ r).take (⟨l.length, .role k⟩ : Layer N W).pos = l := by simp
  have hD : (l ++ k.input ++ r).drop ((⟨l.length, .role k⟩ : Layer N W).pos +
      (⟨l.length, .role k⟩ : Layer N W).op.input.length) = r := by simp [LayerOp.input]
  have happ : (⟨l.length, .role k⟩ : Layer N W).apply ρ.words (l ++ k.input ++ r) =
      l ++ k.output ρ.words ++ r := by
    simp [Layer.apply, LayerOp.input, LayerOp.output, List.drop_append]
  have key := value_layerExpr_role cc mat ((l ++ k.input ++ r).take l.length)
    ((l ++ k.input ++ r).drop (l.length + (LayerOp.role k : LayerOp N W).input.length)) k
    (l ++ k.input ++ r) ((⟨l.length, .role k⟩ : Layer N W).apply ρ.words (l ++ k.input ++ r))
    (by simp [LayerOp.input]) rfl a cl cs cr
    (fun j => by rw [hl j]; simp) hcs g hg hlaw
  rw [runVec_cons mat _ _ _ [] hfit _ (value_castExpr_mulVec mat _ rfl _
    (vecOf cc (l ++ k.input ++ r) (fun j => (a j, cl j ++ cs j ++ cr j)))
    (vecOf cc ((⟨l.length, .role k⟩ : Layer N W).apply ρ.words (l ++ k.input ++ r))
      (fun p : ι × κ => (a p.1 * (g (cs p.1) p.2).1, cl p.1 ++ (g (cs p.1) p.2).2 ++ cr p.1))) key)]
  show runVec mat ((⟨l.length, .role k⟩ : Layer N W).apply ρ.words (l ++ k.input ++ r))
    (vecOf cc ((⟨l.length, .role k⟩ : Layer N W).apply ρ.words (l ++ k.input ++ r))
      (fun p : ι × κ => (a p.1 * (g (cs p.1) p.2).1, cl p.1 ++ (g (cs p.1) p.2).2 ++ cr p.1))
      (((⟨l.length, .role k⟩ : Layer N W).apply ρ.words (l ++ k.input ++ r)).map ρ.letter)) [] = _
  rw [happ]
  rfl

omit cc mat in
/-- The port readers run on the word unchanged. -/
theorem runLayers_ports (words : W → List (LineLetter N)) (l r ws : List (CompiledLetter N)) :
    runLayers words (l ++ ws ++ r)
      ((sortPorts ws).map fun p => (⟨l.length + p.1, .read p.2⟩ : Layer N W)) = some (l ++ ws ++ r) := by
  have := run_reads words (l ++ ws ++ r) ((sortPorts ws).map fun p => (l.length + p.1, p.2)) (by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    have := mem_sortPorts hp
    rw [List.append_assoc, List.getElem?_append_right (by omega)]
    simp only [Nat.add_sub_cancel_left]
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp this).1]
    exact this)
  simpa [List.map_map, Function.comp_def] using this

omit cc mat in
/-- Every layer of the port readers is a read operation. -/
theorem ports_reads (ws : List (CompiledLetter N)) (c : ℕ) :
    ∀ ℓ ∈ (sortPorts ws).map (fun p => (⟨c + p.1, .read p.2⟩ : Layer N W)), ∃ a, ℓ.op = .read a := by
  intro ℓ hℓ
  obtain ⟨p, -, rfl⟩ := List.mem_map.mp hℓ
  exact ⟨p.2, rfl⟩

/-- **A guarded role** (a role with readers on its sort ports) at the position of its input word,
on a combination of product vectors. -/
theorem runVec_guarded (l r : List (CompiledLetter N)) (k : CompiledRole N W)
    {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → 𝕜) (cl cs cr : ι → List (Fin n))
    (hl : ∀ j, (cl j).length = sortCount l) (hcs : ∀ j, (cs j).length = sortCount k.input)
    (g : List (Fin n) → κ → 𝕜 × List (Fin n))
    (hg : ∀ j t, (g (cs j) t).2.length = sortCount (k.output ρ.words))
    (hlaw : ∀ j, roleValue mat k *ᵥ wv cc k.input (cs j) =
      vecOf cc (k.output ρ.words) (g (cs j)) ((k.output ρ.words).map ρ.letter)) :
    runVec mat (l ++ k.input ++ r)
        (vecOf cc (l ++ k.input ++ r) (fun j => (a j, cl j ++ cs j ++ cr j))
          ((l ++ k.input ++ r).map ρ.letter)) ((Group.guarded l.length k).layers ρ.words) =
      some ⟨l ++ k.output ρ.words ++ r, vecOf cc (l ++ k.output ρ.words ++ r)
        (fun p : ι × κ => (a p.1 * (g (cs p.1) p.2).1, cl p.1 ++ (g (cs p.1) p.2).2 ++ cr p.1))
        ((l ++ k.output ρ.words ++ r).map ρ.letter)⟩ := by
  simp only [Group.layers]
  rw [runVec_append, runVec_append,
    runVec_reads cc mat _ _ _ _ (ports_reads _ _) (runLayers_ports ρ.words l r k.input),
    Option.bind_some, runVec_roleLayer cc mat l r k a cl cs cr hl hcs g hg hlaw, Option.bind_some,
    runVec_reads cc mat _ _ _ _ (ports_reads _ _) (runLayers_ports ρ.words l r (k.output ρ.words))]

/-- **A bare role** at the position of its input word, on a combination of product vectors. -/
theorem runVec_plain (l r : List (CompiledLetter N)) (k : CompiledRole N W)
    {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → 𝕜) (cl cs cr : ι → List (Fin n))
    (hl : ∀ j, (cl j).length = sortCount l) (hcs : ∀ j, (cs j).length = sortCount k.input)
    (g : List (Fin n) → κ → 𝕜 × List (Fin n))
    (hg : ∀ j t, (g (cs j) t).2.length = sortCount (k.output ρ.words))
    (hlaw : ∀ j, roleValue mat k *ᵥ wv cc k.input (cs j) =
      vecOf cc (k.output ρ.words) (g (cs j)) ((k.output ρ.words).map ρ.letter)) :
    runVec mat (l ++ k.input ++ r)
        (vecOf cc (l ++ k.input ++ r) (fun j => (a j, cl j ++ cs j ++ cr j))
          ((l ++ k.input ++ r).map ρ.letter)) ((Group.plain l.length k).layers ρ.words) =
      some ⟨l ++ k.output ρ.words ++ r, vecOf cc (l ++ k.output ρ.words ++ r)
        (fun p : ι × κ => (a p.1 * (g (cs p.1) p.2).1, cl p.1 ++ (g (cs p.1) p.2).2 ++ cr p.1))
        ((l ++ k.output ρ.words ++ r).map ρ.letter)⟩ :=
  runVec_roleLayer cc mat l r k a cl cs cr hl hcs g hg hlaw

end SymPlGH.Evaluation.Ordinary.TypedRecord
