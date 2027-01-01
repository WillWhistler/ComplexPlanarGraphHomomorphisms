module

public import SymPlGH.Paper.Section14RecordPlusEntryIslandTreeStrip
public import SymPlGH.Paper.Section14RecordPlusEntryIslandTreeProd
public import SymPlGH.Paper.Section14RecordPlusEntryRailValues
public import SymPlGH.Even.Direct.StripCat

/-!
# The rail of the island comparison as a passage block (Lemma 14.37, Section 14.10)

The rail of a string `v` from `Aᵛ v A` to `v` is the block of the passage of the strand through the word of `v`
(`railFn`): the strand enters at the leg `Aᵛ` and leaves at the leg `A`. The passage of a concatenated word is
sequential (`wordBlock_append`), so the rail of `Y Uc Yᵛ` is the passage through `Y`, the rail of `Uc` and the passage
through `Yᵛ` (`railFn_strip`), and the rail of `Ua Ub` is the rail of `Ua` followed by the rail of `Ub`, the strand
leaving the first at the colour at which it enters the second (`railFn_prod`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open Matrix SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open scoped BigOperators

variable {n : ℕ} (dim : Fin n → ℕ) {𝕜 : Type} [CommRing 𝕜] (N : ℕ) (g : Blocks 𝕜) (hiL : Fin n → Letter)
  (aV a : Fin n)

/-- **The rail of a string** `v`, `Aᵛ v A → v`: at the output `o` and the input `(z, u, x)` the block
`h^v_(x z)(o, u)` of the passage of the strand through the word of `v`. -/
def railFn (v : List (Fin n)) (o : WordIdx dim v) (X : WordIdx dim ([aV] ++ (v ++ [a]))) : 𝕜 :=
  wordBlock N g (v.map hiL) (triR [aV] v [a] X).1.val (triL [aV] v [a] X).1.val (idxList dim v o)
    (idxList dim v (triM [aV] v [a] X))

/-- **The passage block through a word** `Y`, between the colours of two legs: at the output `yo`, the colour `x`
leaving, the colour `z` entering and the input `yi`. -/
def railPassBlock {b c : Fin n} (Y : List (Fin n)) (yo : WordIdx dim Y) (x : WordIdx dim [b]) (z : WordIdx dim [c])
    (yi : WordIdx dim Y) : 𝕜 :=
  wordBlock N g (Y.map hiL) x.1.val z.1.val (idxList dim Y yo) (idxList dim Y yi)

/-- The index of a one-letter word of dimension `N`. -/
def wordIdxSingleEquiv {b : Fin n} (hb : dim b = N) : WordIdx dim [b] ≃ Fin N :=
  (Equiv.prodPUnit (Fin (dim b))).trans (finCongr hb)

@[simp] theorem wordIdxSingleEquiv_val {b : Fin n} (hb : dim b = N) (x : WordIdx dim [b]) :
    (wordIdxSingleEquiv dim N hb x).val = x.1.val := rfl

theorem idxList_tri (X M W : List (Fin n)) (m : WordIdx dim (X ++ (M ++ W))) :
    idxList dim (X ++ (M ++ W)) m = idxList dim X (triL X M W m) ++ (idxList dim M (triM X M W m) ++
      idxList dim W (triR X M W m)) := by
  rw [idxList_append, idxList_append]

variable {dim N g hiL aV a}

theorem triL_triMk {X M W : List (Fin n)} (x : WordIdx dim X) (m : WordIdx dim M) (w : WordIdx dim W) :
    triL X M W (triMk X M W x m w) = x := by simp [triL, triMk]

theorem triM_triMk {X M W : List (Fin n)} (x : WordIdx dim X) (m : WordIdx dim M) (w : WordIdx dim W) :
    triM X M W (triMk X M W x m w) = m := by simp [triM, triMk]

theorem triR_triMk {X M W : List (Fin n)} (x : WordIdx dim X) (m : WordIdx dim M) (w : WordIdx dim W) :
    triR X M W (triMk X M W x m w) = w := by simp [triR, triMk]

/-- **The rail of `Y Uc Yᵛ` is the passage through `Y`, the rail of `Uc` and the passage through `Yᵛ`.** -/
theorem railFn_strip (hV : dim aV = N) (hA : dim a = N) (Y Yv Uc : List (Fin n)) (o : WordIdx dim (Y ++ (Uc ++ Yv)))
    (X : WordIdx dim ([aV] ++ ((Y ++ (Uc ++ Yv)) ++ [a]))) :
    railFn dim N g hiL aV a (Y ++ (Uc ++ Yv)) o X = ∑ xV, ∑ xA,
      railPassBlock dim N g hiL Y (triL Y Uc Yv o) xV (triL [aV] (Y ++ (Uc ++ Yv)) [a] X)
          (triL Y Uc Yv (triM [aV] (Y ++ (Uc ++ Yv)) [a] X)) *
        railFn dim N g hiL aV a Uc (triM Y Uc Yv o)
          (triMk [aV] Uc [a] xV (triM Y Uc Yv (triM [aV] (Y ++ (Uc ++ Yv)) [a] X)) xA) *
        railPassBlock dim N g hiL Yv (triR Y Uc Yv o) (triR [aV] (Y ++ (Uc ++ Yv)) [a] X) xA
          (triR Y Uc Yv (triM [aV] (Y ++ (Uc ++ Yv)) [a] X)) := by
  have hz : (triL [aV] (Y ++ (Uc ++ Yv)) [a] X).1.val < N :=
    (wordIdxSingleEquiv dim N hV (triL [aV] (Y ++ (Uc ++ Yv)) [a] X)).isLt
  unfold railFn railPassBlock
  rw [idxList_tri dim Y Uc Yv o, idxList_tri dim Y Uc Yv (triM [aV] (Y ++ (Uc ++ Yv)) [a] X), List.map_append,
    List.map_append, wordBlock_append N g _ _ _ _ _ _ _ _ hz (by simp [length_idxList]) (by simp [length_idxList])]
  symm
  refine Fintype.sum_equiv (wordIdxSingleEquiv dim N hV) _ _ (fun xV => ?_)
  rw [wordBlock_append N g _ _ _ _ _ _ _ _ (wordIdxSingleEquiv dim N hV xV).isLt (by simp [length_idxList])
    (by simp [length_idxList]), Finset.mul_sum]
  refine Fintype.sum_equiv (wordIdxSingleEquiv dim N hA) _ _ (fun xA => ?_)
  rw [triL_triMk, triM_triMk, triR_triMk, wordIdxSingleEquiv_val, wordIdxSingleEquiv_val]
  ring


/-- The identification of the colour wire with its dual on indices: the two letters have the same dimension. -/
def railE (h : dim a = dim aV) : WordIdx dim [a] ≃ WordIdx dim [aV] :=
  Equiv.prodCongr (finCongr h) (Equiv.refl _)

@[simp] theorem railE_val (h : dim a = dim aV) (x : WordIdx dim [a]) : (railE h x).1.val = x.1.val := rfl

set_option maxHeartbeats 1000000 in
/-- **The rail of `Ua Ub` is the rail of `Ua` followed by the rail of `Ub`**, the strand leaving the first at the
colour at which it enters the second. -/
theorem railFn_prod (hV : dim aV = N) (hA : dim a = N) (Ua Ub : List (Fin n)) (o : WordIdx dim (Ua ++ Ub))
    (X : WordIdx dim ([aV] ++ ((Ua ++ Ub) ++ [a]))) :
    railFn dim N g hiL aV a (Ua ++ Ub) o X =
      ∑ x : WordIdx dim ([aV] ++ (Ua ++ [a])), ∑ x' : WordIdx dim ([aV] ++ (Ub ++ [a])),
        railFn dim N g hiL aV a Ua (appendEquiv dim Ua Ub o).1 x *
          railFn dim N g hiL aV a Ub (appendEquiv dim Ua Ub o).2 x' *
          (if X = (appendEquiv dim [aV] ((Ua ++ Ub) ++ [a])).symm ((appendEquiv dim [aV] (Ua ++ [a]) x).1,
                (appendEquiv dim (Ua ++ Ub) [a]).symm ((appendEquiv dim Ua Ub).symm
                  ((appendEquiv dim Ua [a] (appendEquiv dim [aV] (Ua ++ [a]) x).2).1,
                    (appendEquiv dim Ub [a] (appendEquiv dim [aV] (Ub ++ [a]) x').2).1),
                  (appendEquiv dim Ub [a] (appendEquiv dim [aV] (Ub ++ [a]) x').2).2)) ∧
              railE (hA.trans hV.symm) (appendEquiv dim Ua [a] (appendEquiv dim [aV] (Ua ++ [a]) x).2).2 =
                (appendEquiv dim [aV] (Ub ++ [a]) x').1 then 1 else 0) := by
  set XV := triL [aV] (Ua ++ Ub) [a] X
  set XA := triR [aV] (Ua ++ Ub) [a] X
  set X₁ := (appendEquiv dim Ua Ub (triM [aV] (Ua ++ Ub) [a] X)).1
  set X₂ := (appendEquiv dim Ua Ub (triM [aV] (Ua ++ Ub) [a] X)).2
  have hX : X = (appendEquiv dim [aV] ((Ua ++ Ub) ++ [a])).symm (XV,
      (appendEquiv dim (Ua ++ Ub) [a]).symm ((appendEquiv dim Ua Ub).symm (X₁, X₂), XA)) := by
    simp [XV, XA, X₁, X₂, triL, triM, triR]
  have key : ∀ (xV : WordIdx dim [aV]) (xm : WordIdx dim Ua) (x'm : WordIdx dim Ub) (x'A : WordIdx dim [a]),
      (X = (appendEquiv dim [aV] ((Ua ++ Ub) ++ [a])).symm (xV,
        (appendEquiv dim (Ua ++ Ub) [a]).symm ((appendEquiv dim Ua Ub).symm (xm, x'm), x'A))) ↔
        (xV = XV ∧ xm = X₁ ∧ x'm = X₂ ∧ x'A = XA) := by
    rw [hX]
    simp only [EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
    tauto
  rw [sum_tri]
  simp only [triMk, Equiv.apply_symm_apply]
  conv_rhs => enter [2, xV, 2, xm, 2, xA]; rw [sum_tri]
  simp only [triMk, Equiv.apply_symm_apply, key]
  rw [Fintype.sum_eq_single XV (fun x hx => by simp [hx])]
  rw [Fintype.sum_eq_single X₁ (fun x hx => by simp [hx])]
  have hz : XV.1.val < N := (wordIdxSingleEquiv dim N hV XV).isLt
  have hL : railFn dim N g hiL aV a (Ua ++ Ub) o X = ∑ k : Fin N,
      wordBlock N g (Ua.map hiL) k.val XV.1.val (idxList dim Ua (appendEquiv dim Ua Ub o).1) (idxList dim Ua X₁) *
        wordBlock N g (Ub.map hiL) XA.1.val k.val (idxList dim Ub (appendEquiv dim Ua Ub o).2) (idxList dim Ub X₂) := by
    unfold railFn
    rw [idxList_append dim Ua Ub o, idxList_append dim Ua Ub (triM [aV] (Ua ++ Ub) [a] X), List.map_append,
      wordBlock_append N g _ _ _ _ _ _ _ _ hz (by simp [length_idxList]) (by simp [length_idxList])]
  rw [hL]
  symm
  apply Fintype.sum_equiv (wordIdxSingleEquiv dim N hA)
  intro k
  rw [Fintype.sum_eq_single (railE (hA.trans hV.symm) k)
    (fun x hx => by simp [Ne.symm hx])]
  rw [Fintype.sum_eq_single X₂ (fun x hx => by simp [hx])]
  rw [Fintype.sum_eq_single XA (fun x hx => by simp [hx])]
  simp only [and_self, ite_true, mul_one]
  unfold railFn
  simp only [triL, triM, triR, Equiv.apply_symm_apply]
  rw [railE_val, wordIdxSingleEquiv_val]

/-- **An expression with the entries of the rail block of a word has the rail of its string.** -/
theorem value_eq_railFn {S : CouponSignature n} {mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) 𝕜}
    (U : List (Fin n)) (W : Word) (hW : U.map hiL = W)
    (E : SymPlGH.Evaluation.Odd.Record.Expr S ([aV] ++ (U ++ [a])) U)
    (hE : MapRep dim mat E (railBlockV N g W)) (o : WordIdx dim U) (X : WordIdx dim ([aV] ++ (U ++ [a]))) :
    Expr.value dim mat E o X = railFn dim N g hiL aV a U o X := by
  rw [hE o X, railFn, idxList_tri dim [aV] U [a] X]
  subst hW
  obtain ⟨xV, ⟨⟩⟩ := triL [aV] U [a] X
  obtain ⟨xA, ⟨⟩⟩ := triR [aV] U [a] X
  have hl : (idxList dim U (triM [aV] U [a] X)).length = (U.map hiL).length := by
    rw [length_idxList, List.length_map]
  unfold railBlockV
  simp only [idxList, List.singleton_append, List.headD_cons, List.drop_succ_cons, List.drop_zero]
  rw [List.take_left' hl]
  congr 1
  simp [List.getD_eq_getElem?_getD, ← hl]

end SymPlGH.Paper.Section14Record
