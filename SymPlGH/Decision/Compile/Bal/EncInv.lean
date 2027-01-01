module

public import SymPlGH.Decision.Compile.Bal.SkelTransfer
public import SymPlGH.Decision.Compile.Bal.RowsRd

/-!
# The encoding blocks of a shape do not read its matrices, identities or queries

Lemma 43.2 and Section 43. The encoding blocks of a general word (`encBlocks`), with their codes and
tokens, depend only on the letters, the actions, the passages and the blocks of the decompositions listed by a
shape, not on its matrix list, its further identities or its queries (`encBlocks_withMEQ`). So an extension of a
shape and its completion by universal diagram lists have the encoding blocks of the shape
(`Shape.encBlocks_extend`, `Shape.encBlocks_extend_fillUniv`), with the same codes of the general words and of the
blocks (`Shape.gl'_canonG_withMEQ`, `blkNl_withMEQ`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Decision.Compile.Bal

open SymPlGH.Decision.Compile SymPlGH.Decision.Run SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words

namespace Shape

/-- **The shape `s` with the matrix list `m`, the further identities `e` and the queries `qs`.** -/
def withMEQ (s : Shape) (m : List (ℕ × ℕ × Option (List (List NumC)))) (e : List (List MTok × List MTok))
    (qs : List (List ℕ × List ℕ × List (List ℕ))) : Shape :=
  (s.1, s.2.1, m, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1, s.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.1,
    s.2.2.2.2.2.2.2.2.1, qs, e, s.2.2.2.2.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.2.2.2.2.1,
    s.2.2.2.2.2.2.2.2.2.2.2.2.2)

variable (s : Shape) (m : List (ℕ × ℕ × Option (List (List NumC)))) (e : List (List MTok × List MTok))
  (qs : List (List ℕ × List ℕ × List (List ℕ)))

/-- Extending a shape by slots and identities is replacing its matrices and identities. -/
theorem extend_eq_withMEQ (tl : List DSlot) (extra : List (List MTok × List MTok)) :
    s.extend tl extra = s.withMEQ (s.mats ++ tl.map DSlot.entry) extra s.queries := rfl

/-- Extending a shape by slots and identities and completing it is the shape with the extended
    matrices, identities and completed queries. -/
theorem extend_fillUniv_eq_withMEQ (tl : List DSlot) (extra : List (List MTok × List MTok)) :
    (s.extend tl extra).fillUniv =
      s.withMEQ (s.mats ++ tl.map DSlot.entry) extra (s.extend tl extra).fillUniv.queries := rfl

/-- Replacing matrices, identities and queries does not change the letter codes. -/
theorem gc_withMEQ (L : (s.withMEQ m e qs).Sym ⊕ (s.withMEQ m e qs).Rem) : (s.withMEQ m e qs).gc L = s.gc L := by
  cases L <;> rfl

/-- Replacing matrices, identities and queries does not change the code lists of words. -/
theorem gl'_withMEQ : ∀ X : Word ((s.withMEQ m e qs).Sym ⊕ (s.withMEQ m e qs).Rem),
    (s.withMEQ m e qs).gl' X = s.gl' X
  | .empty => rfl
  | .letter L => congrArg (fun c => [c]) (gc_withMEQ s m e qs L)
  | .tensor X Y => by
    show (s.withMEQ m e qs).gl' X ++ (s.withMEQ m e qs).gl' Y = s.gl' X ++ s.gl' Y
    rw [gl'_withMEQ X, gl'_withMEQ Y]

/-- The realized canonical word of a code list does not depend on the matrices, identities and
    queries of the shape. -/
theorem gl'_canonG_withMEQ (cs : List ℕ) :
    (s.withMEQ m e qs).gl' ((s.withMEQ m e qs).canonG cs) = s.gl' (s.canonG cs) := by
  rw [gl'_withMEQ]; rfl

/-- Replacing matrices, identities and queries does not change the remainder code lists. -/
theorem rl_withMEQ (i : Option (s.withMEQ m e qs).Rem) : (s.withMEQ m e qs).rl i = s.rl i := by
  cases i <;> rfl

/-- Replacing matrices, identities and queries does not change the codes of remainder positions. -/
theorem ocode_withMEQ (i : Option (s.withMEQ m e qs).Rem) : (s.withMEQ m e qs).ocode i = s.ocode i := by
  cases i <;> rfl

end Shape

open Shape

variable (s : Shape) (m : List (ℕ × ℕ × Option (List (List NumC)))) (e : List (List MTok × List MTok))
  (qs : List (List ℕ × List ℕ × List (List ℕ))) (bas : List ℕ)

/-- Replacing matrices, identities and queries does not change the block letter lists. -/
theorem blkNl_withMEQ (k : ℕ) (u : List ℕ) : blkNl (s.withMEQ m e qs) k u = blkNl s k u := by
  rw [blkNl, blkNl, rl_withMEQ]; rfl

/-- Replacing matrices, identities and queries does not change the projection programs. -/
theorem tFP_withMEQ : ∀ l : List ℕ, tFP (s.withMEQ m e qs) l = tFP s l
  | [] => rfl
  | [_] => rfl
  | c :: d :: l => by
    rw [tFP, tFP, tFP_withMEQ (d :: l)]; rfl

/-- Replacing matrices, identities and queries does not change the left action programs. -/
theorem tLact_withMEQ (l : List ℕ) (i : ℕ) : tLact (s.withMEQ m e qs) l i = tLact s l i := rfl

/-- Replacing matrices, identities and queries does not change the right action programs. -/
theorem tRact_withMEQ : ∀ (l : List ℕ) (i : ℕ), tRact (s.withMEQ m e qs) l i = tRact s l i
  | [], _ => rfl
  | [_], _ => rfl
  | c :: d :: l, i => by
    rw [tRact, tRact, tRact_withMEQ (d :: l) i]; rfl

/-- Replacing matrices, identities and queries does not change the left unitor programs. -/
theorem tLu_withMEQ (l : List ℕ) : tLu (s.withMEQ m e qs) bas l = tLu s bas l := by
  simp only [tLu, tFP_withMEQ, tLact_withMEQ]; rfl

/-- Replacing matrices, identities and queries does not change the right unitor programs. -/
theorem tRu_withMEQ (l : List ℕ) : tRu (s.withMEQ m e qs) bas l = tRu s bas l := by
  simp only [tRu, tFP_withMEQ, tRact_withMEQ]; rfl

/-- Replacing matrices, identities and queries does not change the left whiskering programs. -/
theorem tWl_withMEQ (lX lZ : List ℕ) (g : List MTok) : tWl (s.withMEQ m e qs) lX lZ g = tWl s lX lZ g := by
  simp only [tWl, tFP_withMEQ]

/-- Replacing matrices, identities and queries does not change the right whiskering programs. -/
theorem tWr_withMEQ (lY lZ : List ℕ) (f : List MTok) : tWr (s.withMEQ m e qs) lY lZ f = tWr s lY lZ f := by
  simp only [tWr, tFP_withMEQ]

/-- Replacing matrices, identities and queries does not change the start programs. -/
theorem startT_withMEQ (lX : List ℕ) : startT (s.withMEQ m e qs) bas lX = startT s bas lX := by
  simp only [startT, tLu_withMEQ, tRu_withMEQ, tWr_withMEQ]

/-- Replacing matrices, identities and queries does not change the first cabling block. -/
theorem blkCab0_withMEQ (lX : List ℕ) : blkCab0 (s.withMEQ m e qs) bas lX = blkCab0 s bas lX := by
  simp only [blkCab0, tLu_withMEQ, tRu_withMEQ]

/-- Replacing matrices, identities and queries does not change the leaf cabling blocks. -/
theorem blkCabLeaf_withMEQ (lX : List ℕ) (h : ℕ → List MTok) :
    blkCabLeaf (s.withMEQ m e qs) bas lX h = blkCabLeaf s bas lX h := by
  funext c
  simp only [blkCabLeaf, blkCab0_withMEQ]
  rfl

/-- Replacing matrices, identities and queries does not change the node cabling blocks. -/
theorem blkCabNd_withMEQ (lX : List ℕ) : blkCabNd (s.withMEQ m e qs) lX = blkCabNd s lX := by
  funext p q
  simp only [blkCabNd, tFP_withMEQ, tWl_withMEQ, tWr_withMEQ]

/-- Replacing matrices, identities and queries does not change the placement blocks. -/
theorem blkPl_withMEQ (u : List ℕ) (n : ℕ) : blkPl (s.withMEQ m e qs) bas u n = blkPl s bas u n := by
  simp only [blkPl, blkCab0_withMEQ, blkCabLeaf_withMEQ, blkCabNd_withMEQ]
  rfl

/-- Replacing matrices, identities and queries does not change the leaf blocks. -/
theorem blkLeaf_withMEQ (c k : ℕ) (u : List ℕ) : blkLeaf (s.withMEQ m e qs) bas c k u = blkLeaf s bas c k u := by
  simp only [blkLeaf, blkNl_withMEQ, tRu_withMEQ, tFP_withMEQ, tWl_withMEQ, tWr_withMEQ, blkPl_withMEQ,
    rl_withMEQ, ocode_withMEQ]
  rfl

/-- Replacing matrices, identities and queries does not change the step blocks. -/
theorem blkStep_withMEQ (c : ℕ) (rest : List ℕ) : blkStep (s.withMEQ m e qs) bas c rest = blkStep s bas c rest := by
  funext t
  simp only [blkStep, blkLeaf_withMEQ, tWr_withMEQ, blkNl_withMEQ, tFP_withMEQ, gl'_canonG_withMEQ]
  rfl

/-- Replacing matrices, identities and queries does not change the final blocks. -/
theorem blkFinal_withMEQ (c : ℕ) : blkFinal (s.withMEQ m e qs) bas c = blkFinal s bas c := by
  funext t
  simp only [blkFinal, blkLeaf_withMEQ]

/-- Replacing matrices, identities and queries does not change the forward pass of the encoding
    blocks. -/
theorem blkPass_withMEQ : ∀ (l : List ℕ) (ts : List BlkD), blkPass (s.withMEQ m e qs) bas l ts = blkPass s bas l ts
  | [], ts => by
    simp only [blkPass, tRu_withMEQ, blkNl_withMEQ]
    rfl
  | [c], ts => by simp only [blkPass, blkFinal_withMEQ]
  | c :: d :: l, ts => by
    rw [blkPass, blkPass, blkStep_withMEQ, blkPass_withMEQ (d :: l)]

/-- **The encoding blocks do not read the matrices, the further identities or the queries.** -/
theorem encBlocks_withMEQ (cs : List ℕ) : encBlocks (s.withMEQ m e qs) bas cs = encBlocks s bas cs := by
  simp only [encBlocks, blkPass_withMEQ, startT_withMEQ, gl'_canonG_withMEQ]

namespace Shape

variable (tl : List DSlot) (extra : List (List MTok × List MTok))

/-- **An extension has the encoding blocks of the shape.** -/
theorem encBlocks_extend (cs : List ℕ) : encBlocks (s.extend tl extra) bas cs = encBlocks s bas cs := by
  rw [extend_eq_withMEQ, encBlocks_withMEQ]

/-- The encoding blocks of a shape do not change under extension and completion. -/
theorem encBlocks_extend_fillUniv (cs : List ℕ) :
    encBlocks (s.extend tl extra).fillUniv bas cs = encBlocks s bas cs := by
  rw [extend_fillUniv_eq_withMEQ, encBlocks_withMEQ]

/-- The realized canonical word of a code list does not change under extension and completion. -/
theorem gl'_canonG_extend_fillUniv (cs : List ℕ) :
    (s.extend tl extra).fillUniv.gl' ((s.extend tl extra).fillUniv.canonG cs) = s.gl' (s.canonG cs) := by
  rw [extend_fillUniv_eq_withMEQ, gl'_canonG_withMEQ]

/-- The block leaf counts of a shape do not change under extension and completion. -/
theorem blkNl_extend_fillUniv (k : ℕ) (u : List ℕ) : blkNl (s.extend tl extra).fillUniv k u = blkNl s k u := by
  rw [extend_fillUniv_eq_withMEQ, blkNl_withMEQ]

/-! ### The words of a shape with other matrices -/

variable (m : List (ℕ × ℕ × Option (List (List NumC)))) (e : List (List MTok × List MTok))

/-- The canonical words of a shape do not depend on its matrices and identities. -/
theorem canonG_withME (cs : List ℕ) : (s.withME m e).canonG cs = s.canonG cs := rfl

/-- The remainder decoding of a shape does not depend on its matrices and identities. -/
theorem odec_withME (k : ℕ) : (s.withME m e).odec k = s.odec k := rfl

end Shape

/-! ### The readings of the encodings of a model with other matrices -/

section Transfer

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces.Pair

/-- **The readings of the encodings of a model at other matrices are those of the model** (Lemma 43.2): when the
encodings of a model transferred to other matrices and identities (`Model.withME`) are read by token lists, the
encodings of the model at the canonical general word read by these token lists evaluate, at the other matrices, to
their readings in the model, with the sizes of their words in the model. -/
theorem forall₂_encodings_withME {s : Shape} {A A' : ℕ → FM} {M : Model s A} {Dt : M.WData}
    {mm : List (ℕ × ℕ × Option (List (List NumC)))} {ee : List (List MTok × List MTok)}
    {hu : s.UsedOK (s.AgreeAt mm A A')} {cs : List ℕ} {B : List BlkD}
    (h : List.Forall₂ (fun (p : Block (M.withME ee hu).R (M.withME ee hu).D
        (real (gl (M.withME ee hu).R (M.withME ee hu).D) ((s.withME mm ee).canonG cs))) (b : BlkD) =>
      p.1 = (s.withME mm ee).odec b.1 ∧ p.2.1 = (s.withME mm ee).canonS b.2.1 ∧
        RowsRd.RdEv (M.withME ee hu) b.2.2 p.2.2)
      (encodings (Dt.withME ee hu).P (Dt.withME ee hu).E ((s.withME mm ee).canonG cs)) B) :
    List.Forall₂ (fun (p : Block M.R M.D (real (gl M.R M.D) (s.canonG cs))) (b : BlkD) =>
      p.1 = s.odec b.1 ∧ p.2.1 = s.canonS b.2.1 ∧
        RowsTok.Ev ((s.withME mm ee).mat A') (s.withME mm ee).rows (s.withME mm ee).cols b.2.2
          (M.r.osz (normal M.R M.D p.1 p.2.1), M.r.osz (real (gl M.R M.D) (s.canonG cs)), M.r.read p.2.2))
      (encodings Dt.P Dt.E (s.canonG cs)) B := h

end Transfer

/-! ### The encoding blocks of every extension of a skeleton -/

section Corner

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Chains

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {G : BimFunctor d F}
  {κ : Type} [Fintype κ] {R : κ → C} {D : Bool → C} {z : C} {hz : 𝟙 z = 0} {prm : PairInts}
  {bnd : SkelInts → ℕ} {hs : List DSlot} {Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y)}
  {s₀ : Shape} {A₀ : ℕ → FM}

end Corner

end SymPlGH.Decision.Compile.Bal
