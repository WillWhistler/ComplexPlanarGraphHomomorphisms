module

public import SymPlGH.Even.Direct.White.WhitePetalFuseWrite
public import SymPlGH.Even.Direct.DrawingCounts

/-!
# The size of the fused owner

See Section 14. The fusion used here rotates a node
port by port, each rotation wrapping the map in the identities of the rest of the row, so its constructors are not
linear in the disk; they are bounded by a cube. With `P` the ports of the disk, every rotation adds `O(P)`
constructors and at most `P` rotations precede a fusion or a cap, so the greedy elimination of the internal ribbons adds
`O(P²)` per step and `O(P³)` in all (`eliminateNF_bound`); the closing and the last rotation add `O(P²)`. So the recipe
of the fused owner has at most the constructors of the recipes of the disk and a cube of its ports, nodes and internal
ribbons (`FoldedExtraction.fusedOwner_recipe`), and the words written by the fusion are at most a square of them, with
a factor of the number of vacuum letters (`FoldedExtraction.length_fuseMoreOf`).

* `nodeCount_idsE`, `nodeCount_rotPastE`, `nodeCount_capAtE`, `nodeCount_bendE`, `nodeCount_bendInE`,
  `nodeCount_bendOutE`, `ReplayTable.nodeCount_tauE`, `ReplayTable.nodeCount_currentSplitE`.
* `FoldedExtraction.rotKNF_size`, `fuseNF_size`, `capLoopNF_size`, `elimStepNF_bound`, `eliminateNF_bound`,
  `closeNF_size`, `fuseStart_bound`.
* `FoldedExtraction.fusedNode_size`, `FoldedExtraction.fusedOwner_recipe`, `FoldedExtraction.length_fuseMoreOf`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-- Identity expressions have two constructors per address plus one. -/
theorem nodeCount_idsE (e₀ : ℕ) : ∀ as : List ℕ, (idsE e₀ as).nodeCount = 2 * as.length + 1
  | [] => rfl
  | a :: as => by
      simp only [idsE, Expr.nodeCount, nodeCount_idsE e₀ as, List.length_cons]
      omega

/-- The constructor count of rotating past is the counts of `T` and `J`, plus twice the lengths of
    `us` and `rs`, plus 17. -/
theorem nodeCount_rotPastE (e₀ a a' : ℕ) (us rs : List ℕ) (T J : Expr) :
    (rotPastE e₀ a a' us rs T J).nodeCount = T.nodeCount + J.nodeCount + 2 * us.length + 2 * rs.length + 17 := by
  simp only [rotPastE, Expr.nodeCount, nodeCount_idsE]
  omega

/-- The constructor count of capping is the count of `J`, plus twice the lengths of `ls` and `rs`,
    plus 6. -/
theorem nodeCount_capAtE (e₀ a' : ℕ) (ls rs : List ℕ) (J : Expr) :
    (capAtE e₀ a' ls rs J).nodeCount = J.nodeCount + 2 * ls.length + 2 * rs.length + 6 := by
  simp only [capAtE, Expr.nodeCount, nodeCount_idsE]
  omega

/-- The constructor count of a bend is the count of its body, plus twice the lengths of `is` and
    `os`, plus 6. -/
theorem nodeCount_bendE (e₀ s₁ : ℕ) (is os : List ℕ) (β : Expr) :
    (bendE e₀ s₁ is os β).nodeCount = β.nodeCount + 2 * is.length + 2 * os.length + 6 := by
  simp only [bendE, Expr.nodeCount, nodeCount_idsE]
  omega

/-- The constructor count of an input bend is the count of its body, plus twice the length of `us`,
    plus 6. -/
theorem nodeCount_bendInE (e₀ c d : ℕ) (us : List ℕ) (g : Expr) :
    (bendInE e₀ c d us g).nodeCount = g.nodeCount + 2 * us.length + 6 := by
  simp only [bendInE, Expr.nodeCount, nodeCount_idsE]
  omega

/-- The constructor count of an output bend is the count of its body, plus twice the length of
    `vs`, plus 6. -/
theorem nodeCount_bendOutE (e₀ c d : ℕ) (vs : List ℕ) (f : Expr) :
    (bendOutE e₀ c d vs f).nodeCount = f.nodeCount + 2 * vs.length + 6 := by
  simp only [bendOutE, Expr.nodeCount, nodeCount_idsE]
  omega

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The transition expression has nineteen constructors. -/
theorem nodeCount_tauE (e₀ x a b c m c' m' : ℕ) : (T.tauE e₀ x a b c m c' m').nodeCount = 19 := by
  simp only [tauE, nodeCount_bendOutE, nodeCount_bendInE, Expr.nodeCount, List.length_cons, List.length_nil]

/-- The current split has thirteen constructors. -/
theorem nodeCount_currentSplitE (e₀ c s₁ pw l r lab : ℕ) : (currentSplitE e₀ c s₁ pw l r lab).nodeCount = 13 := by
  simp only [currentSplitE, nodeCount_bendE, Expr.nodeCount, List.length_cons, List.length_nil]

end ReplayTable

namespace ReplayTable.FoldedExtraction

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} (X : T.FoldedExtraction)

/-! ## The constructors of the pieces -/

/-- The optional identity has one constructor. -/
theorem nodeCount_idOpt (F : FuseAddrs) (o : Option ℕ) : (X.idOpt F o).nodeCount = 1 := by
  cases o <;> rfl

/-- The optional vacuum expression has one constructor. -/
theorem nodeCount_vexprE (F : FuseAddrs) (o : Option ℕ) : (X.vexprE F o).nodeCount = 1 := by
  cases o <;> rfl

/-- The optional transition has at most nineteen constructors. -/
theorem nodeCount_tauOpt_le (F : FuseAddrs) (ws : WordProgram) (x : ℕ) (o : Option ℕ) :
    (X.tauOpt F ws x o).nodeCount ≤ 19 := by
  cases o with
  | none => simp [tauOpt, Expr.nodeCount]
  | some ω =>
    by_cases hX : ws.word x = []
    · rw [X.tauOpt_nil hX]
      simp [Expr.nodeCount]
    · rw [X.tauOpt_of_ne hX]
      simp only [ReplayTable.nodeCount_tauE, le_refl]

/-- The pair transition has at most forty-three constructors. -/
theorem nodeCount_pairTransE_le (F : FuseAddrs) (ws : WordProgram) (x : ℕ) (fb fa : Option ℕ) :
    (X.pairTransE F ws x fb fa).nodeCount ≤ 43 := by
  have h₁ := X.nodeCount_tauOpt_le F ws x fa
  have h₂ := X.nodeCount_tauOpt_le F ws x fb
  simp only [pairTransE, Expr.nodeCount, nodeCount_idOpt]
  omega

/-- The vacuum join expression has at most thirteen constructors. -/
theorem nodeCount_vjoinE_le (F : FuseAddrs) (ω : ℕ) (o : Option ℕ) : (X.vjoinE F ω o).nodeCount ≤ 13 := by
  cases o with
  | none => simp [vjoinE, nodeCount_idOpt]
  | some ω₂ => simp only [vjoinE, ReplayTable.nodeCount_currentSplitE, le_refl]

/-- The vacuum prepend expression has at most thirty-seven constructors. -/
theorem nodeCount_vprependE_le (F : FuseAddrs) (ws : WordProgram) (o : Option ℕ) (s : Bool) (fb fa : Option ℕ) :
    (X.vprependE F ws o s fb fa).nodeCount ≤ 37 := by
  cases o with
  | none => simp [vprependE, Expr.nodeCount, nodeCount_idOpt]
  | some ω =>
      have h₁ := X.nodeCount_vjoinE_le F ω fb
      have h₂ := X.nodeCount_vjoinE_le F ω fa
      have h₃ := X.nodeCount_tauOpt_le F ws (F.letter (X.vacLetter ω) true) fb
      cases s
      · simp only [vprependE, Bool.false_eq_true, ↓reduceIte, Expr.nodeCount, nodeCount_idOpt]
        omega
      · simp only [vprependE, ↓reduceIte, Expr.nodeCount, nodeCount_idOpt]
        omega

/-- The vacuum normal form expression of `l` has at most `40 l.length + 1` constructors. -/
theorem nodeCount_vnormE_le (F : FuseAddrs) (ws : WordProgram) :
    ∀ l : List (Option ℕ × Bool), (X.vnormE F ws l).nodeCount ≤ 40 * l.length + 1
  | [] => by simp [vnormE, Expr.nodeCount]
  | (o, s) :: fs => by
      have ih := nodeCount_vnormE_le F ws fs
      have hp := X.nodeCount_vprependE_le F ws o s (X.vnormF F ws fs).1 (X.vnormF F ws fs).2
      simp only [vnormE, Expr.nodeCount, nodeCount_idOpt, List.length_cons]
      omega

/-- There is at most one vacuum address. -/
theorem length_vacAddrs_le (F : FuseAddrs) (o : Option ℕ) : (X.vacAddrs F o).length ≤ 1 := by
  cases o <;> simp [vacAddrs]

/-! ## The payloads -/

variable (F : FuseAddrs) (ws : WordProgram) (pa : ℕ × Bool → ℕ)

/-- Rotating a payload adds at most two constructors per remaining port plus sixty-four. -/
theorem rotPay_size (p : ℕ × Bool) (rest : List (ℕ × Bool)) (pay : NFPay K) :
    (X.rotPay F ws pa p rest pay).map.nodeCount ≤ pay.map.nodeCount + 2 * rest.length + 64 := by
  have h₁ := X.nodeCount_pairTransE_le F ws (pa (p.1, !p.2)) pay.fb pay.fa
  have h₂ := X.length_vacAddrs_le F (X.crossF (ws.word (pa (p.1, !p.2))) pay.fb)
  have h₃ := X.length_vacAddrs_le F (X.crossF (ws.word (pa (p.1, !p.2))) pay.fa)
  simp only [rotPay, nodeCount_rotPastE, List.length_append, List.length_map]
  omega

/-- The tensor of two payloads adds at most one hundred sixty-three constructors. -/
theorem tensorPay_size (pay₁ pay₂ : NFPay K) :
    (X.tensorPay F ws pay₁ pay₂).map.nodeCount ≤ pay₁.map.nodeCount + pay₂.map.nodeCount + 163 := by
  have h := X.nodeCount_vnormE_le F ws [(pay₁.fb, true), (pay₁.fa, false), (pay₂.fb, true), (pay₂.fa, false)]
  simp only [List.length_cons, List.length_nil] at h
  simp only [tensorPay, Expr.nodeCount]
  omega

omit [Field K] [StarRing K] in
/-- Capping a payload adds exactly two constructors per port on each side plus six. -/
theorem capNFPay_size (q' : ℕ × Bool) (L R : List (ℕ × Bool)) (pay : NFPay K) :
    (capNFPay F pa q' L R pay).map.nodeCount = pay.map.nodeCount + 2 * L.length + 2 * R.length + 6 := by
  simp only [capNFPay, nodeCount_capAtE, List.length_map]

/-- The owner recipe adds four constructors to the payload. -/
theorem nodeCount_ownerRecipe (pay : NFPay K) : (X.ownerRecipe F pay).nodeCount = pay.map.nodeCount + 4 := by
  simp only [ownerRecipe, Expr.nodeCount, nodeCount_vexprE]
  omega

/-! ## The steps of the fusion -/

/-- Iterated rotation keeps the number of ports. -/
theorem rotKNF_length (k : ℕ) (x : List (ℕ × Bool) × NFPay K) : (X.rotKNF F ws pa k x).1.length = x.1.length := by
  rw [rotKNF_fst, List.length_rotate]

/-- Rotating `k` times adds at most `k` times a linear number of constructors. -/
theorem rotKNF_size : ∀ (k : ℕ) (x : List (ℕ × Bool) × NFPay K),
    (X.rotKNF F ws pa k x).2.map.nodeCount ≤ x.2.map.nodeCount + k * (2 * x.1.length + 64)
  | 0, x => by simp [rotKNF]
  | k + 1, ([], pay) => by simp [rotKNF]
  | k + 1, (p :: row, pay) => by
      have ih := rotKNF_size k (row ++ [p], X.rotPay F ws pa p row pay)
      have hr := X.rotPay_size F ws pa p row pay
      have hl : (row ++ [p]).length = row.length + 1 := by simp
      dsimp only at ih
      rw [hl] at ih
      show (X.rotKNF F ws pa k (row ++ [p], X.rotPay F ws pa p row pay)).2.map.nodeCount ≤
        pay.map.nodeCount + (k + 1) * (2 * (p :: row).length + 64)
      rw [List.length_cons]
      have e : (k + 1) * (2 * (row.length + 1) + 64) =
          k * (2 * (row.length + 1) + 64) + (2 * (row.length + 1) + 64) := Nat.succ_mul _ _
      omega

/-- Fusing two nodes does not increase the number of ports. -/
theorem fuseNF_length (p : ℕ × Bool) (x y : List (ℕ × Bool) × NFPay K) :
    (X.fuseNF F ws pa p x y).1.length ≤ x.1.length + y.1.length := by
  simp only [fuseNF, List.length_append, List.length_dropLast, List.length_tail, rotKNF_length]
  omega

/-- Fusing two nodes adds a number of constructors quadratic in the ports. -/
theorem fuseNF_size (p : ℕ × Bool) (x y : List (ℕ × Bool) × NFPay K) :
    (X.fuseNF F ws pa p x y).2.map.nodeCount ≤
      x.2.map.nodeCount + y.2.map.nodeCount + 300 * (x.1.length + y.1.length + 1) ^ 2 := by
  have kx : x.1.idxOf p ≤ x.1.length := List.idxOf_le_length
  have ky : y.1.idxOf (Direct.mate p) ≤ y.1.length := List.idxOf_le_length
  have rx := X.rotKNF_size F ws pa (x.1.idxOf p) x
  have ry := X.rotKNF_size F ws pa (y.1.idxOf (Direct.mate p) + 1) y
  have t := X.tensorPay_size F ws (X.rotKNF F ws pa (y.1.idxOf (Direct.mate p) + 1) y).2
    (X.rotKNF F ws pa (x.1.idxOf p) x).2
  simp only [fuseNF, capNFPay_size, List.length_dropLast, List.length_tail, rotKNF_length]
  set a := x.1.length
  set b := y.1.length
  have e₁ : x.1.idxOf p * (2 * a + 64) ≤ a * (2 * a + 64) := Nat.mul_le_mul_right _ kx
  have e₂ : (y.1.idxOf (Direct.mate p) + 1) * (2 * b + 64) ≤ (b + 1) * (2 * b + 64) :=
    Nat.mul_le_mul_right _ (by omega)
  have poly : a * (2 * a + 64) + (b + 1) * (2 * b + 64) + 2 * b + 2 * a + 169 ≤ 300 * (a + b + 1) ^ 2 := by
    nlinarith
  omega

/-- Capping a loop does not increase the number of ports. -/
theorem capLoopNF_length (p : ℕ × Bool) (x : List (ℕ × Bool) × NFPay K) :
    (X.capLoopNF F ws pa p x).1.length ≤ x.1.length := by
  simp only [capLoopNF, List.length_drop, rotKNF_length]
  omega

/-- Capping a loop adds a number of constructors quadratic in the ports. -/
theorem capLoopNF_size (p : ℕ × Bool) (x : List (ℕ × Bool) × NFPay K) :
    (X.capLoopNF F ws pa p x).2.map.nodeCount ≤ x.2.map.nodeCount + 300 * (x.1.length + 1) ^ 2 := by
  have kx : x.1.idxOf p ≤ x.1.length := List.idxOf_le_length
  have rx := X.rotKNF_size F ws pa (x.1.idxOf p) x
  simp only [capLoopNF, capNFPay_size, List.length_drop, List.length_nil, rotKNF_length]
  set a := x.1.length
  have e₁ : x.1.idxOf p * (2 * a + 64) ≤ a * (2 * a + 64) := Nat.mul_le_mul_right _ kx
  have poly : a * (2 * a + 64) + 2 * a + 6 ≤ 300 * (a + 1) ^ 2 := by nlinarith
  omega

/-- The ports of a list of nodes of the fusion. -/
def nfPorts (nodes : List (List (ℕ × Bool) × NFPay K)) : ℕ := (nodes.map fun x => x.1.length).sum

/-- The constructors of the maps of a list of nodes of the fusion. -/
def nfSize (nodes : List (List (ℕ × Bool) × NFPay K)) : ℕ := (nodes.map fun x => x.2.map.nodeCount).sum

/-- An elimination step does not increase the ports and adds a number of constructors quadratic in
them. -/
theorem elimStepNF_bound (nodes : List (List (ℕ × Bool) × NFPay K)) :
    nfPorts (X.elimStepNF F ws pa nodes) ≤ nfPorts nodes ∧
      nfSize (X.elimStepNF F ws pa nodes) ≤ nfSize nodes + 300 * (nfPorts nodes + 1) ^ 2 ∧
      (X.elimStepNF F ws pa nodes).length ≤ nodes.length := by
  unfold elimStepNF
  split
  · rename_i p x y rest h
    obtain ⟨perm, -, -⟩ := fuseSplit_spec h
    have hp : nfPorts nodes = x.1.length + y.1.length + nfPorts rest := by
      simp only [nfPorts]; rw [(perm.map _).sum_eq]; simp only [List.map_cons, List.sum_cons]; omega
    have hs : nfSize nodes = x.2.map.nodeCount + y.2.map.nodeCount + nfSize rest := by
      simp only [nfSize]; rw [(perm.map _).sum_eq]; simp only [List.map_cons, List.sum_cons]; omega
    have hl : nodes.length = rest.length + 2 := by rw [perm.length_eq]; simp
    have fl := X.fuseNF_length F ws pa p x y
    have fs := X.fuseNF_size F ws pa p x y
    have mono : (x.1.length + y.1.length + 1) ^ 2 ≤ (nfPorts nodes + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    refine ⟨?_, ?_, ?_⟩
    · simp only [nfPorts, List.map_cons, List.sum_cons] at hp ⊢; omega
    · simp only [nfSize, List.map_cons, List.sum_cons] at hs ⊢; omega
    · simp only [List.length_cons]; omega
  · split
    · rename_i p x rest h
      obtain ⟨perm, -, -⟩ := capSplit_spec h
      have hp : nfPorts nodes = x.1.length + nfPorts rest := by
        simp only [nfPorts]; rw [(perm.map _).sum_eq]; simp only [List.map_cons, List.sum_cons]
      have hs : nfSize nodes = x.2.map.nodeCount + nfSize rest := by
        simp only [nfSize]; rw [(perm.map _).sum_eq]; simp only [List.map_cons, List.sum_cons]
      have hl : nodes.length = rest.length + 1 := by rw [perm.length_eq]; simp
      have fl := X.capLoopNF_length F ws pa p x
      have fs := X.capLoopNF_size F ws pa p x
      have mono : (x.1.length + 1) ^ 2 ≤ (nfPorts nodes + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      refine ⟨?_, ?_, ?_⟩
      · simp only [nfPorts, List.map_cons, List.sum_cons] at hp ⊢; omega
      · simp only [nfSize, List.map_cons, List.sum_cons] at hs ⊢; omega
      · simp only [List.length_cons]; omega
    · exact ⟨le_rfl, by omega, le_rfl⟩

/-- Elimination does not increase the ports and adds a number of constructors quadratic in them per
step. -/
theorem eliminateNF_bound : ∀ (k : ℕ) (nodes : List (List (ℕ × Bool) × NFPay K)),
    nfPorts (X.eliminateNF F ws pa k nodes) ≤ nfPorts nodes ∧
      nfSize (X.eliminateNF F ws pa k nodes) ≤ nfSize nodes + k * (300 * (nfPorts nodes + 1) ^ 2) ∧
      (X.eliminateNF F ws pa k nodes).length ≤ nodes.length
  | 0, nodes => by simp [eliminateNF]
  | k + 1, nodes => by
      obtain ⟨p₁, s₁, l₁⟩ := X.elimStepNF_bound F ws pa nodes
      obtain ⟨p₂, s₂, l₂⟩ := eliminateNF_bound k (X.elimStepNF F ws pa nodes)
      rw [eliminateNF]
      have mono : 300 * (nfPorts (X.elimStepNF F ws pa nodes) + 1) ^ 2 ≤ 300 * (nfPorts nodes + 1) ^ 2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
      have : k * (300 * (nfPorts (X.elimStepNF F ws pa nodes) + 1) ^ 2) ≤ k * (300 * (nfPorts nodes + 1) ^ 2) :=
        Nat.mul_le_mul_left _ mono
      refine ⟨by omega, ?_, by omega⟩
      rw [Nat.succ_mul]
      omega

/-- Closing the nodes adds at most one hundred sixty-three constructors per node plus one. -/
theorem closeNF_size : ∀ nodes : List (List (ℕ × Bool) × NFPay K),
    (X.closeNF F ws nodes).2.map.nodeCount ≤ nfSize nodes + 163 * nodes.length + 1
  | [] => by simp [closeNF, Expr.nodeCount]
  | x :: xs => by
      have ih := closeNF_size xs
      have t := X.tensorPay_size F ws x.2 (X.closeNF F ws xs).2
      simp only [closeNF, nfSize, List.map_cons, List.sum_cons, List.length_cons] at ih t ⊢
      omega

/-- The closed nodes have as many ports as the nodes. -/
theorem closeNF_length (nodes : List (List (ℕ × Bool) × NFPay K)) :
    (X.closeNF F ws nodes).1.length = nfPorts nodes := by
  rw [closeNF_fst, List.length_flatMap]
  rfl

/-! ## The start of the fusion -/

/-- A factor split does not increase the number of constructors. -/
theorem nodeCount_factorSplit_le (e : Expr) : (factorSplit e).2.nodeCount ≤ e.nodeCount := by
  cases e <;> simp [factorSplit, Expr.nodeCount]

variable {F pa} in
/-- The initial payload has at most one more constructor than the recipe objects of its node. -/
theorem initPay_size (rowAddr : ℕ → ℕ) (i : ℕ) (v : MacroVertex) :
    (initPay T F pa rowAddr i v).map.nodeCount ≤ v.recipeCount + 1 := by
  obtain ⟨kind, ports⟩ := v
  rcases kind with l | r
  · simp only [initPay, MacroVertex.recipeCount]
    split_ifs <;> simp [Expr.nodeCount]
  · rcases r with ⟨l, x, y⟩ | w | w | w | ⟨f, J₀⟩ | ⟨f, g⟩
    · simp [initPay, MacroVertex.recipeCount]
    · simp [initPay, MacroVertex.recipeCount]
    · simp [initPay, MacroVertex.recipeCount]
    · simp [initPay, MacroVertex.recipeCount]
    · rcases f with ⟨l, x, y⟩ | w | w | w | ⟨f₁, f₂⟩ | ⟨vb, va⟩
      · simp [initPay, MacroVertex.recipeCount]
      · simp [initPay, MacroVertex.recipeCount]
      · simp [initPay, MacroVertex.recipeCount]
      · simp [initPay, MacroVertex.recipeCount]
      · simp [initPay, MacroVertex.recipeCount]
      · have h₁ := nodeCount_factorSplit_le vb
        have h₂ := nodeCount_factorSplit_le va
        simp only [initPay, MacroVertex.recipeCount, Expr.nodeCount]
        omega
    · simp [initPay, MacroVertex.recipeCount]

omit [Field K] [StarRing K] in
/-- An indexed map with bounded payloads keeps the ports and bounds the sizes. -/
theorem mapIdx_bound (g : ℕ → MacroVertex → List (ℕ × Bool) × NFPay K)
    (hg : ∀ i v, (g i v).1 = v.2 ∧ (g i v).2.map.nodeCount ≤ v.recipeCount + 1) :
    ∀ O : List MacroVertex, nfPorts (O.mapIdx g) = nodeSum (fun v => v.2.length) O ∧
      nfSize (O.mapIdx g) ≤ recipeSum O + O.length ∧ (O.mapIdx g).length = O.length := by
  intro O
  induction O generalizing g with
  | nil => simp [nfPorts, nfSize, recipeSum]
  | cons v O ih =>
      obtain ⟨p, s, l⟩ := ih (fun i => g (i + 1)) (fun i w => hg (i + 1) w)
      have h0 := hg 0 v
      simp only [List.mapIdx_cons, nfPorts, nfSize, List.map_cons, List.sum_cons, nodeSum_cons, recipeSum,
        List.length_cons] at p s l ⊢
      refine ⟨by rw [h0.1, p], by omega, by rw [l]⟩

variable (m : Macro) (O : List MacroVertex) (IO : List ℕ) (Bd : List (ℕ × Bool))

/-- The nodes at the start of the fusion have the ports of the disk and bounded sizes. -/
theorem fuseStart_bound :
    nfPorts (X.fuseStart m O IO Bd) = nodeSum (fun v => v.2.length) O ∧
      nfSize (X.fuseStart m O IO Bd) ≤ recipeSum O + O.length ∧ (X.fuseStart m O IO Bd).length = O.length :=
  mapIdx_bound _ (fun i v => ⟨rfl, initPay_size _ i v⟩) O

/-- A cubic bound on the elimination growth. -/
theorem cube_elim (P o n : ℕ) : n * (300 * (P + 1) ^ 2) ≤ 300 * (P + o + n + 1) ^ 3 := by
  have h1 : n ≤ P + o + n + 1 := by omega
  have h2 : (P + 1) ^ 2 ≤ (P + o + n + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  calc n * (300 * (P + 1) ^ 2) ≤ (P + o + n + 1) * (300 * (P + o + n + 1) ^ 2) :=
        Nat.mul_le_mul h1 (Nat.mul_le_mul_left _ h2)
    _ = 300 * (P + o + n + 1) ^ 3 := by ring

/-- A cubic bound on the closing growth. -/
theorem cube_close (P o n : ℕ) : o + 163 * o + 1 + P * (2 * P + 64) ≤ 300 * (P + o + n + 1) ^ 3 := by
  have e : P * (2 * P + 64) = 2 * (P * P) + 64 * P := by ring
  have e2 : (P + o + n + 1) ^ 2 = (P + o + n + 1) * (P + o + n + 1) := by ring
  have q1 : P * P ≤ (P + o + n + 1) * (P + o + n + 1) := Nat.mul_le_mul (by omega) (by omega)
  have q2 : P + o + n + 1 ≤ (P + o + n + 1) * (P + o + n + 1) := Nat.le_mul_self _
  have h1 : o + 163 * o + 1 + P * (2 * P + 64) ≤ 300 * (P + o + n + 1) ^ 2 := by
    rw [e, e2]
    omega
  have h2 : (P + o + n + 1) ^ 2 ≤ (P + o + n + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-- The rotated closing of the elimination of a start of `o` nodes with `P` ports. -/
theorem fused_general (F : FuseAddrs) (ws : WordProgram) (pa : ℕ × Bool → ℕ) (start : List (List (ℕ × Bool) × NFPay K))
    (b : ℕ × Bool) (n P o R : ℕ) (hp : nfPorts start = P) (hs : nfSize start ≤ R + o) (hl : start.length = o) :
    (X.rotKNF F ws pa ((X.closeNF F ws (X.eliminateNF F ws pa n start)).1.idxOf b)
      (X.closeNF F ws (X.eliminateNF F ws pa n start))).2.map.nodeCount ≤ R + 600 * (P + o + n + 1) ^ 3 := by
  obtain ⟨ep, es, el⟩ := X.eliminateNF_bound F ws pa n start
  have cs := X.closeNF_size F ws (X.eliminateNF F ws pa n start)
  have cl := X.closeNF_length F ws (X.eliminateNF F ws pa n start)
  rw [hp] at ep es
  rw [hl] at el
  generalize X.eliminateNF F ws pa n start = E at ep es el cs cl ⊢
  generalize X.closeNF F ws E = C at cs cl ⊢
  have rs := X.rotKNF_size F ws pa (C.1.idxOf b) C
  have k : C.1.idxOf b ≤ C.1.length := List.idxOf_le_length
  have hC1 : C.1.length ≤ P := by rw [cl]; exact ep
  have e₁ : C.1.idxOf b * (2 * C.1.length + 64) ≤ P * (2 * P + 64) := Nat.mul_le_mul (k.trans hC1) (by omega)
  have e₂ : 163 * E.length ≤ 163 * o := Nat.mul_le_mul_left _ el
  have a₁ := cube_elim P o n
  have a₂ := cube_close P o n
  omega

/-- **The constructors of the fused node**: those of the recipes of the disk and a cube of its ports, nodes and
internal ribbons. -/
theorem fusedNode_size :
    (X.fusedNode m O IO Bd).2.map.nodeCount ≤
      recipeSum O + 600 * (nodeSum (fun v => v.2.length) O + O.length + IO.length + 1) ^ 3 := by
  obtain ⟨sp, ss, sl⟩ := X.fuseStart_bound m O IO Bd
  exact X.fused_general (X.fuseF m O IO Bd) (m.1 ++ X.fuseMoreOf m O IO Bd) (X.fusePA m O IO Bd)
    (X.fuseStart m O IO Bd) (Bd.headD (0, false)) IO.length _ O.length (recipeSum O) sp ss sl

/-- **The recipe of the fused owner** has at most the constructors of the recipes of the disk and a cube of its ports,
nodes and internal ribbons (Section 14). -/
theorem fusedOwner_recipe :
    (X.fusedOwner m O IO Bd).recipeCount ≤
      recipeSum O + 604 * (nodeSum (fun v => v.2.length) O + O.length + IO.length + 1) ^ 3 := by
  have h := X.fusedNode_size m O IO Bd
  have e : (X.fusedOwner m O IO Bd).recipeCount =
      (X.ownerRecipe (X.fuseF m O IO Bd) (X.fusedNode m O IO Bd).2).nodeCount := rfl
  rw [e, X.nodeCount_ownerRecipe]
  have : 4 ≤ 4 * (nodeSum (fun v => v.2.length) O + O.length + IO.length + 1) ^ 3 := by
    have := Nat.one_le_pow 3 (nodeSum (fun v => v.2.length) O + O.length + IO.length + 1) (by omega)
    omega
  omega

/-! ## The words of the fusion -/

/-- The crossing node sequence has at most two nodes per crossing plus one per list. -/
theorem length_crossNodesSeq_le (addr : ℕ → ℕ) : ∀ (n : ℕ) (ξs : List (List (ℕ × Bool))),
    (crossNodesSeq addr n ξs).length ≤ (ξs.map fun ξ => 2 * ξ.length + 1).sum
  | _, [] => by simp [crossNodesSeq]
  | n, ξ :: ξs => by
      have ih := length_crossNodesSeq_le addr (n + (crossNodes addr n ξ).length) ξs
      have h := crossNodes_length_le addr n ξ
      simp only [crossNodesSeq, List.length_append, List.map_cons, List.sum_cons]
      omega

/-- A sum of values at most `c` is at most `c` times the length. -/
theorem sum_le_of_le {α : Type} (f : α → ℕ) (c : ℕ) : ∀ l : List α, (∀ a ∈ l, f a ≤ c) →
    (l.map f).sum ≤ c * l.length
  | [], _ => by simp
  | a :: l, h => by
      have := sum_le_of_le f c l fun b hb => h b (List.mem_cons_of_mem _ hb)
      have := h a List.mem_cons_self
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
      omega

/-- A flat map of lists of length `c` has length `c` times the length. -/
theorem length_flatMap_const {α β : Type} (f : α → List β) (c : ℕ) : ∀ l : List α, (∀ a ∈ l, (f a).length = c) →
    (l.flatMap f).length = c * l.length
  | [], _ => by simp
  | a :: l, h => by
      rw [List.flatMap_cons, List.length_append, h a List.mem_cons_self,
        length_flatMap_const f c l (fun b hb => h b (List.mem_cons_of_mem _ hb)), List.length_cons, Nat.mul_succ]
      omega

/-- There are two fusion entries per row plus one per vacuum letter. -/
theorem length_fuseEntries (n : ℕ) (vl rs : List ℕ) : (fuseEntries n vl rs).length = 2 * rs.length + vl.length := by
  unfold fuseEntries
  rw [List.length_append, length_flatMap_const _ 2 rs (fun _ _ => rfl), List.length_map]

/-- The number of fusion keys, in closed form. -/
theorem length_fuseKeys (n : ℕ) (vl rs : List ℕ) (nrows : ℕ) :
    (fuseKeys n vl rs nrows).length =
      (2 * rs.length + vl.length) * (1 + 2 * vl.length) + vl.length * vl.length + nrows := by
  unfold fuseKeys
  rw [List.length_append, List.length_append, List.length_append, List.length_map,
    length_flatMap_const _ (2 * vl.length) _ (fun c _ => length_flatMap_const _ 2 vl (fun _ _ => rfl)),
    length_flatMap_const _ vl.length vl (fun L _ => by simp), List.length_map, List.length_range, length_fuseEntries]
  ring

/-- **The words written by the fusion** are at most a square of the ports, nodes, internal ribbons and boundary of the
disk, with a factor of the number of vacuum letters. -/
theorem length_fuseMoreOf :
    (X.fuseMoreOf m O IO Bd).length ≤
      50 * (X.vacLetters.length + 1) ^ 2 *
        (nodeSum (fun v => v.2.length) O + O.length + IO.length + Bd.length + 1) ^ 2 := by
  have hrs : (fuseRibs m IO Bd).length = IO.length + Bd.length := by simp [fuseRibs]
  have hrows : (fuseRows m O).length = O.length := by simp [fuseRows]
  have rowLe : ∀ i, ((fuseRows m O).getD i []).length ≤ nodeSum (fun v => v.2.length) O := by
    intro i
    by_cases hi : i < (fuseRows m O).length
    · rw [List.getD_eq_getElem _ _ hi]
      have hmem : (fuseRows m O)[i] ∈ fuseRows m O := List.getElem_mem hi
      obtain ⟨v, hv, e⟩ := List.mem_map.mp hmem
      rw [← e, List.length_map]
      obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hv
      simp only [nodeSum_append, nodeSum_cons]
      omega
    · rw [List.getD_eq_default _ _ (by omega)]
      simp
  have listLe : ∀ ξ ∈ X.fuseLists m.1 X.vacLetters (fuseRibs m IO Bd) (fuseRows m O),
      ξ.length ≤ nodeSum (fun v => v.2.length) O + 3 := by
    intro ξ hξ
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp hξ
    cases k with
    | dualOf a => simp [fuseKeyList]
    | cut c M => simp [fuseKeyList]
    | whole c M => simp [fuseKeyList]
    | prod L R => simp [fuseKeyList]
    | row i => have := rowLe i; simp only [fuseKeyList]; omega
  have seq := length_crossNodesSeq_le id (m.1.length + (X.vacLetters.length + 1))
    (X.fuseLists m.1 X.vacLetters (fuseRibs m IO Bd) (fuseRows m O))
  have sum := sum_le_of_le (fun ξ : List (ℕ × Bool) => 2 * ξ.length + 1) (2 * nodeSum (fun v => v.2.length) O + 7)
    (X.fuseLists m.1 X.vacLetters (fuseRibs m IO Bd) (fuseRows m O)) (fun ξ hξ => by have := listLe ξ hξ; omega)
  have hlen : (X.fuseLists m.1 X.vacLetters (fuseRibs m IO Bd) (fuseRows m O)).length =
      (2 * (IO.length + Bd.length) + X.vacLetters.length) * (1 + 2 * X.vacLetters.length) +
        X.vacLetters.length * X.vacLetters.length + O.length := by
    simp only [fuseLists, List.length_map]
    rw [length_fuseKeys, hrs, hrows]
  have more : (X.fuseMoreOf m O IO Bd).length = X.vacLetters.length + 1 +
      (crossNodesSeq id (m.1.length + (X.vacLetters.length + 1))
        (X.fuseLists m.1 X.vacLetters (fuseRibs m IO Bd) (fuseRows m O))).length := by
    simp only [fuseMoreOf, fuseMore, List.length_append, length_fuseAtoms]
  rw [hlen] at sum
  rw [more]
  generalize nodeSum (fun v => v.2.length) O = P at sum ⊢
  generalize X.vacLetters.length = V at sum seq more ⊢
  generalize hS : P + O.length + IO.length + Bd.length + 1 = S
  have S1 : 1 ≤ S := by omega
  have t1 : 2 * (IO.length + Bd.length) + V ≤ 2 * S * (V + 1) := by nlinarith
  have t2 : (2 * (IO.length + Bd.length) + V) * (1 + 2 * V) ≤ (2 * S * (V + 1)) * (2 * (V + 1)) :=
    Nat.mul_le_mul t1 (by omega)
  have t3 : V * V ≤ (V + 1) ^ 2 * S := by nlinarith
  have t4 : O.length ≤ (V + 1) ^ 2 * S := by nlinarith
  have t5 : (2 * S * (V + 1)) * (2 * (V + 1)) = 4 * ((V + 1) ^ 2 * S) := by ring
  have keys : (2 * (IO.length + Bd.length) + V) * (1 + 2 * V) + V * V + O.length ≤ 6 * ((V + 1) ^ 2 * S) := by
    omega
  have t6 : 2 * P + 7 ≤ 7 * S := by omega
  have t7 : (2 * P + 7) * ((2 * (IO.length + Bd.length) + V) * (1 + 2 * V) + V * V + O.length) ≤
      (7 * S) * (6 * ((V + 1) ^ 2 * S)) := Nat.mul_le_mul t6 keys
  have t8 : (7 * S) * (6 * ((V + 1) ^ 2 * S)) = 42 * ((V + 1) ^ 2 * S ^ 2) := by ring
  have t9 : V + 1 ≤ (V + 1) ^ 2 * S ^ 2 := by
    have : 1 ≤ S ^ 2 := Nat.one_le_pow _ _ S1
    nlinarith
  have t10 : 50 * (V + 1) ^ 2 * S ^ 2 = 50 * ((V + 1) ^ 2 * S ^ 2) := by ring
  rw [t10]
  omega

end ReplayTable.FoldedExtraction

end SymPlGH.Record.Direct
