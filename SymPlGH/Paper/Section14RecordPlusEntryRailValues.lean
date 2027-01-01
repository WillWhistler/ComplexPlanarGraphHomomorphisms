module

public import SymPlGH.Paper.Section14RecordPlusEntryEqValues
public import SymPlGH.Even.Direct.StripCat
public import SymPlGH.Even.Direct.Table.TableWordFoldReps
public import SymPlGH.Even.Direct.WordCupAppend

/-!
# The value of the rail of a detached tree (Section 14.10; Lemma 14.37)

The rail of a string `U` of leaves on the side `s` (`PlusCatalogue.railC`), `Aᵛ U A → U`, is the crossing of the colour
wire `A` with `U` from its right, one leaf after the other from the last (`PlusCatalogue.crossLeft`), then the equality
tensor of two legs on `Aᵛ A`. When the crossing of the colour with one letter `y` has the entries of a block `h^y`, the
crossing with the leaves of a word `w` has the entries of the block of the word (`crossLeft_leaf_value`), and the rail
has them with the strand entering at the leg `Aᵛ` and leaving at the leg `A` (`railC_leaf_value`); the identification of
the dual colour wire with the colour wire is the identity pairing (`copyIdC_value`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.Section14RecordKit
open scoped Kronecker BigOperators

/-! ## Expansions along equalities of words -/

section Generic

variable {n : ℕ} {S : CouponSignature n} {𝕜 : Type} [CommRing 𝕜] (dim : Fin n → ℕ)
  (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) 𝕜)

/-- **An expansion read along equalities of its words** keeps its value. -/
theorem expandVars_retype {Xe : CompressedExpansion S} {ws : WordProgram} {c : CExpr S} {u v u' v' : List (Fin n)}
    {E' : OExpr S u' v'} {ps : List ℕ} (h : CExpr.expandVars Xe ws c = some (⟨u', v', E'⟩, ps)) (hu : u' = u)
    (hv : v' = v) : ∃ E : OExpr S u v, CExpr.expandVars Xe ws c = some (⟨u, v, E⟩, ps) ∧
      ∀ F : List ℕ → List ℕ → 𝕜, ExpValue dim mat E F ↔ ExpValue dim mat E' F := by
  subst hu hv
  exact ⟨E', h, fun _ => Iff.rfl⟩

theorem expandVars_tensor_of {Xe : CompressedExpansion S} {ws : WordProgram} {f g : CExpr S}
    {u v u' v' : List (Fin n)} {e : OExpr S u v} {e' : OExpr S u' v'} {pf pg : List ℕ}
    (hf : CExpr.expandVars Xe ws f = some (⟨u, v, e⟩, pf)) (hg : CExpr.expandVars Xe ws g = some (⟨u', v', e'⟩, pg)) :
    CExpr.expandVars Xe ws (.tensor f g) =
      some (⟨u ++ u', v ++ v', Expr.tensor e e'⟩, pf.map (· + 1) ++ pg.map (· + (1 + Expr.arity e))) := by
  simp only [CExpr.expandVars, hf, hg]

theorem expandVars_comp_of {Xe : CompressedExpansion S} {ws : WordProgram} {f g : CExpr S}
    {u v v' w : List (Fin n)} {e : OExpr S u v} {e' : OExpr S v' w} {pf pg : List ℕ}
    (hf : CExpr.expandVars Xe ws f = some (⟨u, v, e⟩, pf)) (hg : CExpr.expandVars Xe ws g = some (⟨v', w, e'⟩, pg))
    (h : v' = v) :
    CExpr.expandVars Xe ws (.comp f g) =
      some (⟨u, w, Expr.comp e (castSource h e')⟩, pf.map (· + 1) ++ pg.map (· + (1 + Expr.arity e))) := by
  simp only [CExpr.expandVars, hf, hg, dif_pos h]

end Generic

/-! ## The identities and the crossings of leaves -/

section Leaves

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) (Xe : CompressedExpansion P.R.signature)
  (mat : ∀ k, Matrix (WordIdx P.R.letterDim (P.R.signature.output k)) (WordIdx P.R.letterDim (P.R.signature.input k))
    P.L.K)

theorem portWordAt_leaf (a : Letter) (ha : a ∈ Cat.letters) :
    portWordAt (Cat.plusProgram ws) (Cat.leafAddr ws a, false) = [a] := by
  simp [portWordAt, Cat.word_leafAddr ws a ha]

theorem portWordAt_emptyLeaf : portWordAt (Cat.plusProgram ws) (Cat.emptyAddr ws, false) = [] := by
  simp [portWordAt, Cat.word_emptyAddr ws]

theorem leaf_colourLetter_mem (s c : Bool) : Cat.colourLetter s c ∈ Cat.letters := by
  unfold PlusCatalogue.colourLetter
  cases c
  · exact (Cat.colour_mem s).1
  · exact (Cat.colour_mem s).2

/-- The identity of the leaf of a letter. -/
theorem identity_leaf_value (a : Letter) (ha : a ∈ Cat.letters) :
    CExpr.expandVars Xe (Cat.plusProgram ws) (.identity (Cat.leafAddr ws a, false)) =
      some (⟨[Xe.letterOf a], [Xe.letterOf a], Expr.id [Xe.letterOf a]⟩, []) := by
  show some ((⟨_, _, Expr.id ((portWordAt (Cat.plusProgram ws) (Cat.leafAddr ws a, false)).map Xe.letterOf)⟩ :
    Σ u v, OExpr P.R.signature u v), ([] : List ℕ)) = _
  rw [portWordAt_leaf Cat ws a ha]
  rfl

/-- **The identities of the leaves of the letters of a word have the value one.** -/
theorem idPorts_leaf_value : ∀ w : Word, (∀ a ∈ w, a ∈ Cat.letters) →
    ∃ E : OExpr P.R.signature (w.map Xe.letterOf) (w.map Xe.letterOf),
      CExpr.expandVars Xe (Cat.plusProgram ws) (Cat.idPorts ws (Cat.leafPorts ws w)) = some (⟨_, _, E⟩, []) ∧
        Expr.value P.R.letterDim mat E = 1
  | [], _ => by
      refine ⟨Expr.id [], ?_, rfl⟩
      show some ((⟨_, _, Expr.id ((portWordAt (Cat.plusProgram ws) (Cat.emptyAddr ws, false)).map Xe.letterOf)⟩ :
        Σ u v, OExpr P.R.signature u v), ([] : List ℕ)) = _
      rw [portWordAt_emptyLeaf Cat ws]
      rfl
  | [a], h => ⟨Expr.id [Xe.letterOf a], identity_leaf_value Cat ws Xe a (h a List.mem_cons_self), rfl⟩
  | a :: b :: w, h => by
      obtain ⟨E, hE, hv⟩ := idPorts_leaf_value (b :: w) fun x hx => h x (List.mem_cons_of_mem a hx)
      refine ⟨Expr.tensor (Expr.id [Xe.letterOf a]) E, ?_, ?_⟩
      · exact expandVars_tensor_of (identity_leaf_value Cat ws Xe a (h a List.mem_cons_self)) hE
      · show (Expr.value P.R.letterDim mat (Expr.id (S := P.R.signature) [Xe.letterOf a]) ⊗ₖ
          Expr.value P.R.letterDim mat E).submatrix _ _ = 1
        rw [hv]
        show ((1 : Matrix _ _ P.L.K) ⊗ₖ (1 : Matrix _ _ P.L.K)).submatrix _ _ = 1
        rw [Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

/-- **The crossing of a colour letter with the leaf of a letter** reads the table of the crossings between the letter
followed by the colour and the colour followed by the letter. -/
theorem crossLeft1_leaf (s c : Bool) (a : Letter) (ha : a ∈ Cat.letters)
    {E : OExpr P.R.signature ([a, Cat.colourLetter s c].map Xe.letterOf) ([Cat.colourLetter s c, a].map Xe.letterOf)}
    (hE : Xe.table Cat.crossLabel [a, Cat.colourLetter s c] [Cat.colourLetter s c, a] = some E) :
    CExpr.expandVars Xe (Cat.plusProgram ws) (Cat.crossLeft1 ws s c (Cat.leafAddr ws a, false)) =
      some (⟨_, _, E⟩, []) := by
  have hl := Cat.leafAddr_lt ws a ha
  have h1 : portWordAt (Cat.plusProgram ws) (Cat.catAddr ws (Cat.leafAddr ws a) false s c true, false) =
      [a, Cat.colourLetter s c] := by
    simp [portWordAt, Cat.word_catAddr ws _ hl, PlusCatalogue.portNode, Cat.word_leafAddr ws a ha]
  have h2 : portWordAt (Cat.plusProgram ws) (Cat.catAddr ws (Cat.leafAddr ws a) false s c false, false) =
      [Cat.colourLetter s c, a] := by
    simp [portWordAt, Cat.word_catAddr ws _ hl, PlusCatalogue.portNode, Cat.word_leafAddr ws a ha]
  show (Xe.table Cat.crossLabel (portWordAt (Cat.plusProgram ws)
      (Cat.catAddr ws (Cat.leafAddr ws a) false s c true, false))
    (portWordAt (Cat.plusProgram ws) (Cat.catAddr ws (Cat.leafAddr ws a) false s c false, false))).map
      (fun e => ((⟨_, _, e⟩ : Σ u v, OExpr P.R.signature u v), ([] : List ℕ))) = _
  rw [h1, h2, hE]
  rfl

end Leaves

/-! ## The block of a crossing with a word -/

section Blocks

variable {n : ℕ} {S : CouponSignature n} {𝕜 : Type} [CommRing 𝕜] (dim : Fin n → ℕ)
  (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) 𝕜)

/-- **The entries of the crossing of a colour with a word `W` from its right**, `W A → A W`, read at the output
`(m, y')` and the input `(y, c)`: the block `h^W` of the word with the strand entering at `m` and leaving at `c`. -/
def crossBlockV (N : ℕ) (g : Blocks 𝕜) (W : Word) (o i : List ℕ) : 𝕜 :=
  wordBlock N g W (i.getD W.length 0) (o.headD 0) o.tail (i.take W.length)

theorem take_length_succ_append (l : List ℕ) (k b : ℕ) : (l ++ [k, b]).take (l.length + 1) = l ++ [k] := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.cons_append, List.length_cons, List.take_succ_cons, ih]

theorem mapRep_of_value_one {w : List (Fin n)} (E : OExpr S w w) (h : Expr.value dim mat E = 1) :
    MapRep dim mat E (fun o i => if o = i then 1 else 0) := by
  intro y x
  rw [h, Matrix.one_apply]
  simp only [idxList_eq_iff]

theorem wordBlock_one_letter (N : ℕ) (g : Blocks 𝕜) (y : Letter) (j k a' a : ℕ) (hj : j < N) :
    wordBlock N g [y] j k [a'] [a] = g y j k a' a := by
  simp only [wordBlock, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single ⟨j, hj⟩ (fun b _ hb => by
    have : j ≠ b.val := fun e => hb (Fin.ext e.symm)
    simp [this]) (by simp)]
  simp

/-- **One more crossing from the right**: the crossing with `W` and then with the letter `y` before it has the entries
of the block of `W y`. -/
theorem crossStep_mapRep (lo : Letter → Fin n) (g : Blocks 𝕜) {W : Word} (y C : Letter)
    {EA : OExpr S (W.map lo) (W.map lo)} (hA : Expr.value dim mat EA = 1)
    {Ec : OExpr S ([y, C].map lo) ([C, y].map lo)}
    (hc : MapRep dim mat Ec (fun o i => g y (i.getD 1 0) (o.headD 0) (o.getD 1 0) (i.headD 0)))
    {ER : OExpr S ((W ++ [C]).map lo) ((C :: W).map lo)} (hR : MapRep dim mat ER (crossBlockV (dim (lo C)) g W))
    (h : (W ++ [C]).map lo ++ [lo y] = W.map lo ++ [C, y].map lo) :
    MapRep dim mat (Expr.comp (Expr.tensor EA Ec) (castSource h (Expr.tensor ER (Expr.id [lo y]))))
      (crossBlockV (dim (lo C)) g (W ++ [y])) := by
  have m1 := mapRep_tensor (mapRep_of_value_one dim mat EA hA) hc
  have m2 := (mapRep_castSource (dim := dim) (mat := mat) h _ _).mpr (mapRep_tensor hR (mapRep_id (S := S) [lo y]))
  refine (mapRep_comp m1 m2).congr fun yo xi => ?_
  have eo := idxList_append dim ((C :: W).map lo) [lo y] yo
  have ei := idxList_append dim (W.map lo) ([y, C].map lo) xi
  generalize appendEquiv dim ((C :: W).map lo) [lo y] yo = qo at eo
  generalize appendEquiv dim (W.map lo) ([y, C].map lo) xi = qi at ei
  obtain ⟨⟨m0, oW⟩, a', ⟨⟩⟩ := qo
  obtain ⟨iW, a, c, ⟨⟩⟩ := qi
  have lo' : (idxList dim (W.map lo) oW).length = W.length := by rw [length_idxList, List.length_map]
  have li' : (idxList dim (W.map lo) iW).length = W.length := by rw [length_idxList, List.length_map]
  have eo' : idxList dim ((C :: W).map lo ++ [lo y]) yo = (m0.val :: idxList dim (W.map lo) oW) ++ [a'.val] := eo
  have ei' : idxList dim (W.map lo ++ [y, C].map lo) xi = idxList dim (W.map lo) iW ++ [a.val, c.val] := ei
  rw [eo', ei']
  generalize idxList dim (W.map lo) oW = ow at lo'
  simp only [List.length_map, List.length_cons, List.length_append, List.length_singleton]
  have hlz : ∀ z : WordIdx dim (W.map lo), (idxList dim (W.map lo) z).length = W.length := fun z => by
    rw [length_idxList, List.length_map]
  have hpair : ∀ F : WordIdx dim ([C, y].map lo) → 𝕜,
      ∑ t, F t = ∑ k : Fin (dim (lo C)), ∑ b : Fin (dim (lo y)), F (k, b, ()) := fun F => by
    show ∑ t : Fin (dim (lo C)) × (Fin (dim (lo y)) × Unit), F t = _
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun b _ => Fintype.sum_unique _
  have hidx : ∀ (k : Fin (dim (lo C))) (b : Fin (dim (lo y))),
      idxList dim ([C, y].map lo) ((k, b, ()) : WordIdx dim ([C, y].map lo)) = [k.val, b.val] := fun _ _ => rfl
  rw [lsum_append]
  unfold lsum
  rw [Finset.sum_eq_single iW ?_ (by simp)]
  · simp only [hpair, hidx]
    simp only [List.take_left' li', List.drop_left' li', List.cons_append, List.take_succ_cons,
      List.drop_succ_cons, List.take_left' lo', List.drop_left' lo', List.length_nil, zero_add, List.take_zero,
      List.append_nil, ite_true, one_mul]
    generalize idxList dim (W.map lo) iW = iw at li'
    have t1 : ∀ k b : ℕ, (iw ++ [k, b]).take (W.length + 1) = iw ++ [k] := fun k b => by
      rw [← li']; exact take_length_succ_append iw k b
    have t2 : ∀ k b : ℕ, (iw ++ [k, b]).drop (W.length + 1) = [b] := fun k b => by
      rw [← li']; simp
    have t3 : ∀ k : ℕ, (iw ++ [k]).getD W.length 0 = k := fun k => by
      rw [← li', List.getD_append_right _ _ _ _ le_rfl]; simp
    have t4 : ∀ k : ℕ, (iw ++ [k]).take W.length = iw := fun k => List.take_left' li'
    simp only [t1, t2, crossBlockV, t3, t4, List.headD_cons, List.tail_cons]
    have t5 : (iw ++ [a.val, c.val]).getD (W ++ [y]).length 0 = c.val := by
      rw [List.length_append, ← li', List.getD_append_right _ _ _ _ (by simp)]; simp
    have t6 : (iw ++ [a.val, c.val]).take (W ++ [y]).length = iw ++ [a.val] := by
      rw [List.length_append, List.length_singleton]; exact t1 _ _
    rw [t5, t6, wordBlock_append (dim (lo C)) g [y] c.val [a'.val] [a.val] W m0.val ow iw m0.isLt lo' li']
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [wordBlock_one_letter _ g y c.val k.val a'.val a.val c.isLt]
    rw [Finset.sum_eq_single a' (fun b _ hb => by
      have : ¬ ([a'.val] = [b.val]) := fun e => hb (Fin.ext (List.singleton_inj.mp e).symm)
      simp [this]) (by simp)]
    simp
  · intro z _ hz
    have hz' : idxList dim (W.map lo) z ≠ idxList dim (W.map lo) iW := fun e => hz (idxList_injective dim _ e)
    refine Finset.sum_eq_zero fun t _ => ?_
    simp only [List.take_left' (hlz z), List.drop_left' (hlz z), List.take_left' li', List.drop_left' li', hz',
      ↓reduceIte, zero_mul, mul_zero]


/-- **The entries of the rail of a word `w`**, `Aᵛ w A → w`, at the output `r` and the input `z :: (u ++ [x])`: the
block `h^w` of the word with the strand entering at `z` on the leg `Aᵛ` and leaving at `x` on the leg `A`. -/
def railBlockV (N : ℕ) (g : Blocks 𝕜) (W : Word) (o i : List ℕ) : 𝕜 :=
  wordBlock N g W (i.getD (W.length + 1) 0) (i.headD 0) o ((i.drop 1).take W.length)

theorem sum_fin_ite_val {d : ℕ} (z : ℕ) (hz : z < d) (f : ℕ → 𝕜) :
    ∑ m : Fin d, (if z = m.val then f m.val else 0) = f z := by
  rw [Finset.sum_eq_single ⟨z, hz⟩ (fun b _ hb => by
    have : z ≠ b.val := fun e => hb (Fin.ext e.symm)
    simp [this]) (by simp)]
  simp

/-- **The rail of a word**: the crossing of the colour `A` with `w` beside the identity of `Aᵛ`, then the equality
tensor of two legs on `Aᵛ A` beside the identity of `w`, has the entries of the block of the word from `Aᵛ` to `A`. -/
theorem rail_mapRep (lo : Letter → Fin n) (g : Blocks 𝕜) {W : Word} (Av A : Letter) (hd : dim (lo Av) = dim (lo A))
    {EC : OExpr S ((W ++ [A]).map lo) ((A :: W).map lo)} (hC : MapRep dim mat EC (crossBlockV (dim (lo A)) g W))
    {E2 : OExpr S ([Av, A].map lo) []}
    (h2 : MapRep dim mat E2 (fun o i => if o = [] ∧ i.headD 0 = i.getD 1 0 then 1 else 0))
    {EI : OExpr S (W.map lo) (W.map lo)} (hI : Expr.value dim mat EI = 1)
    (h : [Av, A].map lo ++ W.map lo = [lo Av] ++ (A :: W).map lo) :
    MapRep dim mat (Expr.comp (Expr.tensor (Expr.id [lo Av]) EC) (castSource h (Expr.tensor E2 EI)))
      (railBlockV (dim (lo A)) g W) := by
  have m1 := mapRep_tensor (mapRep_id (S := S) (dim := dim) (mat := mat) [lo Av]) hC
  have m2 := (mapRep_castSource (dim := dim) (mat := mat) h _ _).mpr
    (mapRep_tensor h2 (mapRep_of_value_one dim mat EI hI))
  refine (mapRep_comp m1 m2).congr fun yo xi => ?_
  obtain ⟨a, xr⟩ := xi
  have ei : idxList dim ([lo Av] ++ (W ++ [A]).map lo) (a, xr) = a.val :: idxList dim ((W ++ [A]).map lo) xr := rfl
  rw [ei]
  generalize idxList dim ((W ++ [A]).map lo) xr = rest
  have hsum : ∀ H : List ℕ → 𝕜, lsum dim ([lo Av] ++ (A :: W).map lo) H =
      ∑ z : Fin (dim (lo Av)), ∑ m : Fin (dim (lo A)), ∑ rr : WordIdx dim (W.map lo),
        H (z.val :: m.val :: idxList dim (W.map lo) rr) := fun H => by
    unfold lsum
    show ∑ t : Fin (dim (lo Av)) × (Fin (dim (lo A)) × WordIdx dim (W.map lo)), _ = _
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Fintype.sum_prod_type]
    rfl
  rw [hsum]
  have hlz : ∀ rr : WordIdx dim (W.map lo), (idxList dim (W.map lo) rr).length = W.length := fun rr => by
    rw [length_idxList, List.length_map]
  simp only [List.length_map, List.length_cons, List.length_nil, List.length_singleton, List.take_zero,
    List.drop_zero, List.take_succ_cons, List.drop_succ_cons, List.headD_cons, List.getD_cons_succ,
    List.getD_cons_zero, true_and, List.cons.injEq, and_true]
  change WordIdx dim (W.map lo) at yo
  have eyo : idxList dim ([] ++ List.map lo W) yo = idxList dim (W.map lo) yo := rfl
  rw [eyo]
  have hc : ∀ (x : Fin (dim (lo Av))) (x1 : Fin (dim (lo A))),
      (∑ x2 : WordIdx dim (W.map lo), ((if x.val = x1.val then (1 : 𝕜) else 0) *
          if idxList dim (W.map lo) yo = idxList dim (W.map lo) x2 then 1 else 0) *
        ((if x.val = a.val then 1 else 0) * crossBlockV (dim (lo A)) g W (x1.val :: idxList dim (W.map lo) x2) rest)) =
      (if x.val = x1.val then (1 : 𝕜) else 0) *
        ((if x.val = a.val then 1 else 0) * crossBlockV (dim (lo A)) g W (x1.val :: idxList dim (W.map lo) yo) rest) := by
    intro x x1
    rw [Finset.sum_eq_single yo (fun rr _ hrr => by
      have : ¬ idxList dim (W.map lo) yo = idxList dim (W.map lo) rr :=
        fun e => hrr (idxList_injective dim _ e).symm
      simp [this]) (by simp)]
    simp
  simp only [hc]
  rw [Finset.sum_eq_single a (fun b _ hb => by
    have : ¬ (b.val = a.val) := fun e => hb (Fin.ext e)
    simp [this]) (by simp)]
  simp only [ite_true, one_mul, ite_mul, zero_mul]
  rw [sum_fin_ite_val a.val (hd ▸ a.isLt) (fun m => crossBlockV (dim (lo A)) g W (m :: idxList dim (W.map lo) yo) rest)]
  simp only [crossBlockV, railBlockV, List.headD_cons, List.tail_cons, List.getD_cons_succ, List.drop_succ_cons,
    List.drop_zero]

/-- **The equality tensor of one leg followed by that of three legs** is the equality tensor of two legs `[] → A A`. -/
theorem oneDup_mapRep {a : Fin n} {E1 : OExpr S [] [a]} (h1 : MapRep dim mat E1 (fun _ _ => 1))
    {E3 : OExpr S [a] [a, a]} (h3 : MapRep dim mat E3 (fun o i => if o = i ++ i then 1 else 0)) :
    MapRep dim mat (Expr.comp E1 (castSource rfl E3)) (fun o _ => if o.headD 0 = o.getD 1 0 then 1 else 0) := by
  refine (mapRep_comp h1 ((mapRep_castSource rfl E3 _).mpr h3)).congr fun yo xi => ?_
  obtain ⟨p, q, ⟨⟩⟩ := yo
  show lsum dim [a] (fun m => (if [p.val, q.val] = m ++ m then (1 : 𝕜) else 0) * 1) =
    if p.val = q.val then 1 else 0
  simp only [lsum_cons, lsum_nil, List.cons_append, List.nil_append, List.cons.injEq, and_true, mul_one]
  by_cases hpq : p.val = q.val
  · rw [if_pos hpq, Finset.sum_eq_single p (fun b _ hb => by
      have : ¬ (p.val = b.val) := fun e => hb (Fin.ext e.symm)
      simp [this]) (by simp)]
    simp [hpq]
  · rw [if_neg hpq]
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hb : p.val = b.val
    · have : ¬ q.val = b.val := fun e => hpq (hb.trans e.symm)
      simp [hb, this]
    · simp [hb]

/-- **The identification of the dual colour wire with the colour wire** (`Aᵛ → A`) is the identity pairing: the
equality tensors of one and three legs beside `Aᵛ`, then that of two legs on `Aᵛ A`. -/
theorem copyId_mapRep (lo : Letter → Fin n) (Av A : Letter) (hd : dim (lo Av) = dim (lo A))
    {E1 : OExpr S [] [lo A]} (h1 : MapRep dim mat E1 (fun _ _ => 1))
    {E3 : OExpr S [lo A] [lo A, lo A]} (h3 : MapRep dim mat E3 (fun o i => if o = i ++ i then 1 else 0))
    {E2 : OExpr S ([Av, A].map lo) []}
    (h2 : MapRep dim mat E2 (fun o i => if o = [] ∧ i.headD 0 = i.getD 1 0 then 1 else 0))
    (h : [Av, A].map lo ++ [lo A] = [lo Av] ++ [lo A, lo A]) :
    MapRep dim mat (Expr.comp (Expr.tensor (Expr.id [lo Av]) (Expr.comp E1 (castSource rfl E3)))
      (castSource h (Expr.tensor E2 (Expr.id [lo A])))) (fun o i => if o = i then 1 else 0) := by
  have m1 := mapRep_tensor (mapRep_id (S := S) (dim := dim) (mat := mat) [lo Av]) (oneDup_mapRep dim mat h1 h3)
  have m2 := (mapRep_castSource (dim := dim) (mat := mat) h _ _).mpr
    (mapRep_tensor h2 (mapRep_id (S := S) (dim := dim) (mat := mat) [lo A]))
  refine (mapRep_comp m1 m2).congr fun yo xi => ?_
  obtain ⟨r, ⟨⟩⟩ := yo
  obtain ⟨c, ⟨⟩⟩ := xi
  have er : idxList dim ([] ++ [lo A]) ((r, ()) : WordIdx dim ([] ++ [lo A])) = [r.val] := rfl
  have ec : idxList dim ([lo Av] ++ []) ((c, ()) : WordIdx dim ([lo Av] ++ [])) = [c.val] := rfl
  rw [er, ec]
  show lsum dim [lo Av, lo A, lo A] _ = if [r.val] = [c.val] then 1 else 0
  simp only [lsum_cons, lsum_nil, List.length_map, List.length_cons, List.length_nil, List.take_zero, List.drop_zero, List.take_succ_cons,
    List.drop_succ_cons, List.headD_cons, List.getD_cons_succ, List.getD_cons_zero, true_and, List.cons.injEq,
    and_true, List.take_nil, List.drop_nil]
  rw [Finset.sum_eq_single c (fun b _ hb => by
    have : ¬ (b.val = c.val) := fun e => hb (Fin.ext e)
    simp [this]) (by simp)]
  simp only [ite_true, one_mul, mul_one]
  rw [Finset.sum_eq_single (⟨c.val, hd ▸ c.isLt⟩ : Fin (dim (lo A))) (fun b _ hb => by
    have : ¬ (c.val = b.val) := fun e => hb (Fin.ext e.symm)
    simp [this]) (by simp)]
  simp only [ite_true, one_mul]
  by_cases hrc : r.val = c.val
  · rw [Finset.sum_eq_single r (fun b _ hb => by
      have : ¬ (r.val = b.val) := fun e => hb (Fin.ext e.symm)
      simp [this]) (by simp)]
    simp [hrc]
  · refine (Finset.sum_eq_zero fun b _ => ?_).trans (by simp [hrc])
    by_cases hb : r.val = b.val
    · have : ¬ c.val = b.val := fun e => hrc (hb.trans e.symm)
      simp [hb, this]
    · simp [hb]

end Blocks

/-! ## The crossing with the leaves of a word -/

section CrossLeaves

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) (Xe : CompressedExpansion P.R.signature)
  (mat : ∀ k, Matrix (WordIdx P.R.letterDim (P.R.signature.output k)) (WordIdx P.R.letterDim (P.R.signature.input k))
    P.L.K)

/-- **The crossing of a colour with one letter has the entries of a block**: the table of the crossings has an entry
between the letter followed by the colour and the colour followed by the letter, with the entries of the block `h^y`
of the letter, the strand entering at the output of the colour and leaving at its input. -/
def CrossesBy (s c : Bool) (g : Blocks P.L.K) (y : Letter) : Prop :=
  y ∈ Cat.letters ∧ ∃ E, Xe.table Cat.crossLabel [y, Cat.colourLetter s c] [Cat.colourLetter s c, y] = some E ∧
    MapRep P.R.letterDim mat E (fun o i => g y (i.getD 1 0) (o.headD 0) (o.getD 1 0) (i.headD 0))

/-- **The crossing of a colour with the leaves of a word given in reverse order** has the entries of the block of the
word. -/
theorem crossLeftRev_leaf_value (s c : Bool) (g : Blocks P.L.K) : ∀ rs : Word, (∀ y ∈ rs, CrossesBy Cat Xe mat s c g y) →
    ∃ E : OExpr P.R.signature ((rs.reverse ++ [Cat.colourLetter s c]).map Xe.letterOf)
        ((Cat.colourLetter s c :: rs.reverse).map Xe.letterOf),
      CExpr.expandVars Xe (Cat.plusProgram ws) (Cat.crossLeftRev ws s c (Cat.leafPorts ws rs)) =
          some (⟨_, _, E⟩, []) ∧
        MapRep P.R.letterDim mat E (crossBlockV (P.R.letterDim (Xe.letterOf (Cat.colourLetter s c))) g rs.reverse)
  | [], _ => by
      refine ⟨Expr.id [Xe.letterOf (Cat.colourLetter s c)],
        identity_leaf_value Cat ws Xe _ (leaf_colourLetter_mem Cat s c), ?_⟩
      refine (mapRep_id (S := P.R.signature) (dim := P.R.letterDim) (mat := mat) [Xe.letterOf (Cat.colourLetter s c)]).congr
        fun yo xi => ?_
      obtain ⟨a, ⟨⟩⟩ := yo
      obtain ⟨b, ⟨⟩⟩ := xi
      show (if [a.val] = [b.val] then (1 : P.L.K) else 0) = wordBlock _ g [] b.val a.val [] []
      simp only [wordBlock, List.cons.injEq, and_true]
      by_cases h : a.val = b.val
      · simp [h]
      · simp [h, Ne.symm h]
  | y :: rs, h => by
      obtain ⟨hy, Ec, hEc, hc⟩ := h y List.mem_cons_self
      have hrs : ∀ z ∈ rs, CrossesBy Cat Xe mat s c g z := fun z hz => h z (List.mem_cons_of_mem y hz)
      obtain ⟨ER, hER, hR⟩ := crossLeftRev_leaf_value s c g rs hrs
      have hlet : ∀ a ∈ rs.reverse, a ∈ Cat.letters := fun a ha => (hrs a (List.mem_reverse.mp ha)).1
      obtain ⟨EA, hEA, hA⟩ := idPorts_leaf_value Cat ws Xe mat rs.reverse hlet
      have hrev : (Cat.leafPorts ws rs).reverse = Cat.leafPorts ws rs.reverse := by
        simp [PlusCatalogue.leafPorts, List.map_reverse]
      have ht1 := expandVars_tensor_of (hrev ▸ hEA) (crossLeft1_leaf Cat ws Xe s c y hy hEc)
      have ht2 := expandVars_tensor_of hER (identity_leaf_value Cat ws Xe y hy)
      have hmid : ((rs.reverse ++ [Cat.colourLetter s c]).map Xe.letterOf) ++ [Xe.letterOf y] =
          rs.reverse.map Xe.letterOf ++ [Cat.colourLetter s c, y].map Xe.letterOf := by simp
      have hcomp := expandVars_comp_of ht1 ht2 hmid
      obtain ⟨E, hE, hv⟩ := expandVars_retype P.R.letterDim mat hcomp
        (by simp : rs.reverse.map Xe.letterOf ++ [y, Cat.colourLetter s c].map Xe.letterOf =
          ((y :: rs).reverse ++ [Cat.colourLetter s c]).map Xe.letterOf)
        (by simp : (Cat.colourLetter s c :: rs.reverse).map Xe.letterOf ++ [Xe.letterOf y] =
          (Cat.colourLetter s c :: (y :: rs).reverse).map Xe.letterOf)
      refine ⟨E, hE.trans rfl, ?_⟩
      have key := crossStep_mapRep P.R.letterDim mat Xe.letterOf g y (Cat.colourLetter s c) hA hc hR hmid
      exact MapRep.congr ((hv _).mpr key) fun _ _ =>
        congrFun (congrFun (congrArg (crossBlockV _ g) (List.reverse_cons (a := y) (as := rs)).symm) _) _

/-- **The crossing of a colour with the leaves of a word** has the entries of the block of the word. -/
theorem crossLeft_leaf_value (s c : Bool) (g : Blocks P.L.K) (w : Word) (hw : ∀ y ∈ w, CrossesBy Cat Xe mat s c g y) :
    ∃ E : OExpr P.R.signature ((w ++ [Cat.colourLetter s c]).map Xe.letterOf)
        ((Cat.colourLetter s c :: w).map Xe.letterOf),
      CExpr.expandVars Xe (Cat.plusProgram ws) (Cat.crossLeft ws s c (Cat.leafPorts ws w)) = some (⟨_, _, E⟩, []) ∧
        MapRep P.R.letterDim mat E (crossBlockV (P.R.letterDim (Xe.letterOf (Cat.colourLetter s c))) g w) := by
  have hrev : (Cat.leafPorts ws w).reverse = Cat.leafPorts ws w.reverse := by
    simp [PlusCatalogue.leafPorts, List.map_reverse]
  obtain ⟨E', hE', hv'⟩ := crossLeftRev_leaf_value Cat ws Xe mat s c g w.reverse
    (fun y hy => hw y (List.mem_reverse.mp hy))
  have hE'' : CExpr.expandVars Xe (Cat.plusProgram ws) (Cat.crossLeft ws s c (Cat.leafPorts ws w)) =
      some (⟨_, _, E'⟩, []) := by
    unfold PlusCatalogue.crossLeft
    rw [hrev]
    exact hE'
  obtain ⟨E, hE, hv⟩ := expandVars_retype P.R.letterDim mat hE''
    (by rw [List.reverse_reverse]) (by rw [List.reverse_reverse])
  refine ⟨E, hE, (hv _).mpr ?_⟩
  exact MapRep.congr hv' fun _ _ =>
    congrFun (congrFun (congrArg (crossBlockV _ g) (List.reverse_reverse w)) _) _

/-- **The rail of the leaves of a word** (`Aᵛ w A → w`, form with the variables of the equality tensor of two legs):
when the colour `A` crosses every letter of the word by a block and the equality tensor of two legs is the identity
pairing, the rail has the entries of the block of the word from the leg `Aᵛ` to the leg `A`. -/
theorem railC_leaf_value (s : Bool) (g : Blocks P.L.K) (w : Word) (hw : ∀ y ∈ w, CrossesBy Cat Xe mat s false g y)
    (hd : P.R.letterDim (Xe.letterOf (Cat.colourLetter s true)) = P.R.letterDim (Xe.letterOf (Cat.colourLetter s false)))
    (two : CExpr P.R.signature) {E2 : OExpr P.R.signature ([Cat.colourLetter s true, Cat.colourLetter s false].map
      Xe.letterOf) []} {ps : List ℕ}
    (h2e : CExpr.expandVars Xe (Cat.plusProgram ws) two = some (⟨_, _, E2⟩, ps))
    (h2 : MapRep P.R.letterDim mat E2 (fun o i => if o = [] ∧ i.headD 0 = i.getD 1 0 then 1 else 0)) :
    ∃ (E : OExpr P.R.signature (([Cat.colourLetter s true] ++ (w ++ [Cat.colourLetter s false])).map Xe.letterOf)
        (w.map Xe.letterOf)) (ps' : List ℕ),
      CExpr.expandVars Xe (Cat.plusProgram ws) (Cat.railC ws s two (Cat.leafPorts ws w)) = some (⟨_, _, E⟩, ps') ∧
        MapRep P.R.letterDim mat E (railBlockV (P.R.letterDim (Xe.letterOf (Cat.colourLetter s false))) g w) := by
  obtain ⟨EC, hEC, hC⟩ := crossLeft_leaf_value Cat ws Xe mat s false g w hw
  obtain ⟨EI, hEI, hI⟩ := idPorts_leaf_value Cat ws Xe mat w fun y hy => (hw y hy).1
  have ht1 := expandVars_tensor_of (identity_leaf_value Cat ws Xe _ (leaf_colourLetter_mem Cat s true)) hEC
  have ht2 := expandVars_tensor_of h2e hEI
  have hmid : [Cat.colourLetter s true, Cat.colourLetter s false].map Xe.letterOf ++ w.map Xe.letterOf =
      [Xe.letterOf (Cat.colourLetter s true)] ++ (Cat.colourLetter s false :: w).map Xe.letterOf := by simp
  have hcomp := expandVars_comp_of ht1 ht2 hmid
  obtain ⟨E, hE, hv⟩ := expandVars_retype P.R.letterDim mat hcomp
    (by simp : [Xe.letterOf (Cat.colourLetter s true)] ++ (w ++ [Cat.colourLetter s false]).map Xe.letterOf =
      ([Cat.colourLetter s true] ++ (w ++ [Cat.colourLetter s false])).map Xe.letterOf)
    (by simp : ([] : List (Fin P.R.letters)) ++ w.map Xe.letterOf = w.map Xe.letterOf)
  exact ⟨E, _, hE, (hv _).mpr (rail_mapRep P.R.letterDim mat Xe.letterOf g _ _ hd hC h2 hI hmid)⟩

/-- **The identification of the dual colour wire with the colour wire** (`Aᵛ → A`, form with the variables of the
equality tensors) is the identity pairing, when the equality tensors of one, three and two legs have their entries. -/
theorem copyIdC_value (s : Bool)
    (hd : P.R.letterDim (Xe.letterOf (Cat.colourLetter s true)) = P.R.letterDim (Xe.letterOf (Cat.colourLetter s false)))
    {one dup two : CExpr P.R.signature} {E1 : OExpr P.R.signature [] [Xe.letterOf (Cat.colourLetter s false)]}
    {E3 : OExpr P.R.signature [Xe.letterOf (Cat.colourLetter s false)]
      [Xe.letterOf (Cat.colourLetter s false), Xe.letterOf (Cat.colourLetter s false)]}
    {E2 : OExpr P.R.signature ([Cat.colourLetter s true, Cat.colourLetter s false].map Xe.letterOf) []}
    {ps1 ps3 ps2 : List ℕ}
    (h1e : CExpr.expandVars Xe (Cat.plusProgram ws) one = some (⟨_, _, E1⟩, ps1))
    (h3e : CExpr.expandVars Xe (Cat.plusProgram ws) dup = some (⟨_, _, E3⟩, ps3))
    (h2e : CExpr.expandVars Xe (Cat.plusProgram ws) two = some (⟨_, _, E2⟩, ps2))
    (h1 : MapRep P.R.letterDim mat E1 (fun _ _ => 1))
    (h3 : MapRep P.R.letterDim mat E3 (fun o i => if o = i ++ i then 1 else 0))
    (h2 : MapRep P.R.letterDim mat E2 (fun o i => if o = [] ∧ i.headD 0 = i.getD 1 0 then 1 else 0)) :
    ∃ (E : OExpr P.R.signature [Xe.letterOf (Cat.colourLetter s true)] [Xe.letterOf (Cat.colourLetter s false)])
      (ps : List ℕ), CExpr.expandVars Xe (Cat.plusProgram ws) (Cat.copyIdC ws s one dup two) = some (⟨_, _, E⟩, ps) ∧
        MapRep P.R.letterDim mat E (fun o i => if o = i then 1 else 0) := by
  have hc := expandVars_comp_of h1e h3e rfl
  have ht1 := expandVars_tensor_of (identity_leaf_value Cat ws Xe _ (leaf_colourLetter_mem Cat s true)) hc
  have ht2 := expandVars_tensor_of h2e (identity_leaf_value Cat ws Xe _ (leaf_colourLetter_mem Cat s false))
  have hmid : [Cat.colourLetter s true, Cat.colourLetter s false].map Xe.letterOf ++
      [Xe.letterOf (Cat.colourLetter s false)] = [Xe.letterOf (Cat.colourLetter s true)] ++
        [Xe.letterOf (Cat.colourLetter s false), Xe.letterOf (Cat.colourLetter s false)] := rfl
  have hcomp := expandVars_comp_of ht1 ht2 hmid
  obtain ⟨E, hE, hv⟩ := expandVars_retype P.R.letterDim mat hcomp (List.append_nil _) (List.nil_append _)
  exact ⟨E, _, hE, (hv (fun o i => if o = i then 1 else 0)).mpr
    (copyId_mapRep P.R.letterDim mat Xe.letterOf _ _ hd h1 h3 h2 hmid)⟩

end CrossLeaves

end SymPlGH.Paper.Section14Record
