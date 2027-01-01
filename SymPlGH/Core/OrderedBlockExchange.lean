module

public import SymPlGH.Core.Code.CodeDiagramWordCrossingBase
public import SymPlGH.Core.Physical.PhysicalExchangeLocality
public import SymPlGH.Core.RegularProductBraidedCommutativity
public import SymPlGH.Core.RegularProductMatchingSupport

/-!
# The ordered crossing and the physical block permutation
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.CopyPartition

open Equiv Matrix
open scoped Classical Kronecker

/-- Place a consecutive interval at its original physical offset. -/
private def segmentPorts (start count width : ℕ) (fits : start + count ≤ width) :
    Fin count ↪ Fin width where
  toFun i := ⟨start + i.val, by have := i.isLt; omega⟩
  inj' i j h := Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)

/-- Move the first block past the second while preserving the
addresses within both blocks. -/
private def orderedBlockSwap (m n : ℕ) : Perm (Fin (m+n)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumComm (Fin m) (Fin n)).trans
    (finSumFinEquiv.trans (finCongr (Nat.add_comm n m))))

private theorem orderedBlockSwap_val (m n : ℕ) (i : Fin (m+n)) :
    (orderedBlockSwap m n i).val = if i.val < m then i.val + n else i.val - m := by
  induction i using Fin.addCases with
  | left i =>
    rw [show orderedBlockSwap m n (Fin.castAdd n i) =
        Fin.cast (Nat.add_comm n m) (Fin.natAdd n i) from by
      simp only [orderedBlockSwap,Equiv.trans_apply,← finSumFinEquiv_apply_left,
        Equiv.symm_apply_apply,Equiv.sumComm_apply,Sum.swap_inl,finSumFinEquiv_apply_right,finCongr_apply]]
    simp [i.isLt,Nat.add_comm]
  | right i =>
    rw [show orderedBlockSwap m n (Fin.natAdd m i) =
        Fin.cast (Nat.add_comm n m) (Fin.castAdd m i) from by
      simp only [orderedBlockSwap,Equiv.trans_apply,← finSumFinEquiv_apply_right,
        Equiv.symm_apply_apply,Equiv.sumComm_apply,Sum.swap_inr,finSumFinEquiv_apply_left,finCongr_apply]]
    simp

private theorem orderedBlockSwap_segment_val (start m n width : ℕ) (fits : start + (m+n) ≤ width)
    (i : Fin width) :
    ((orderedBlockSwap m n).viaEmbedding (segmentPorts start (m+n) width fits) i).val =
      if start ≤ i.val ∧ i.val < start + (m+n) then
        if i.val < start + m then i.val + n else i.val - m
      else i.val := by
  let f := segmentPorts start (m+n) width fits
  by_cases inside : start ≤ i.val ∧ i.val < start + (m+n)
  · let j : Fin (m+n) := ⟨i.val - start, by omega⟩
    have atIndex : f j = i := Fin.ext (by change start + (i.val-start) = i.val; omega)
    have loc : ((orderedBlockSwap m n).viaEmbedding f i).val =
        start + (orderedBlockSwap m n j).val := by
      rw [← atIndex,Perm.viaEmbedding_apply]
      rfl
    rw [show segmentPorts start (m+n) width fits = f from rfl, loc,ite_eq_left inside,
      orderedBlockSwap_val]
    dsimp only [j]
    split_ifs <;> omega
  · have outside : i ∉ Set.range f := by
      rintro ⟨j,rfl⟩
      apply inside
      change start ≤ start+j.val ∧ start+j.val < start+(m+n)
      have := j.isLt
      omega
    rw [show segmentPorts start (m+n) width fits = f from rfl,ite_eq_right inside,
      Perm.viaEmbedding_apply_of_notMem _ _ _ outside]

private theorem orderedBlockSwap_add_left (a b n : ℕ) :
    orderedBlockSwap (a+b) n =
      Perm.viaEmbeddingHom (segmentPorts 0 (a+n) ((a+b)+n) (by omega)) (orderedBlockSwap a n) *
      Perm.viaEmbeddingHom (segmentPorts a (b+n) ((a+b)+n) (by omega)) (orderedBlockSwap b n) := by
  ext i : 1
  apply Fin.ext
  rw [Perm.mul_apply,Perm.viaEmbeddingHom_apply,Perm.viaEmbeddingHom_apply,orderedBlockSwap_val,
    orderedBlockSwap_segment_val,orderedBlockSwap_segment_val]
  split_ifs at * <;> omega

private theorem orderedBlockSwap_flip (m n : ℕ) :
    (orderedBlockSwap m n)⁻¹ =
      (finCongr (Nat.add_comm n m)).permCongr (orderedBlockSwap n m) := by
  have comp : ((finCongr (Nat.add_comm n m)).permCongr (orderedBlockSwap n m)) *
      orderedBlockSwap m n = 1 := by
    ext i : 1
    apply Fin.ext
    change (Fin.cast (Nat.add_comm n m)
      (orderedBlockSwap n m (Fin.cast (Nat.add_comm m n) (orderedBlockSwap m n i)))).val = i.val
    rw [Fin.val_cast,orderedBlockSwap_val,Fin.val_cast,orderedBlockSwap_val]
    split_ifs <;> omega
  exact (eq_inv_of_mul_eq_one_left comp).symm

private theorem orderedBlockSwap_equalBlocks (n : ℕ) :
    orderedBlockSwap n n = groupedCableBlockSwap n := by
  ext i : 1
  induction i using Fin.addCases with
  | left i =>
    rw [groupedCableBlockSwap_left]
    apply Fin.ext
    simp [orderedBlockSwap_val,i.isLt,Nat.add_comm]
  | right i =>
    rw [groupedCableBlockSwap_right]
    apply Fin.ext
    simp [orderedBlockSwap_val]

private theorem segmentPorts_consecutive {p q : ℕ} (start : ℕ) (fits : start + (p+1) ≤ q+1) :
    PreservesConsecutivePorts (segmentPorts start (p+1) (q+1) fits) := by
  intro i
  change start+i.val+1 = start+(i.val+1)
  omega

variable {I : Type} [Fintype I] [DecidableEq I]

local notation "K" => CodeWordIndex I

private def appendWord {a b width : ℕ} (h : a+b = width) : K a × K b ≃ K width :=
  (Fin.appendEquiv a b).trans (Equiv.arrowCongr (finCongr h) (Equiv.refl I))

omit [Fintype I] [DecidableEq I] in
private theorem appendWord_asFunction {a b width : ℕ} (h : a+b = width) (x : K a) (y : K b) :
    appendWord h (x,y) = Fin.append x y ∘ Fin.cast h.symm := by
  funext i
  rfl

private theorem localize_at_prefix {a b width : ℕ} (h : a+b = width)
    (table : Matrix (K a) (K a) ℂ) (x y : K a) (u v : K b) :
    localizeMatrix (segmentPorts 0 a width (by omega)) table (appendWord h (x,u)) (appendWord h (y,v)) =
      table x y * (1 : Matrix (K b) (K b) ℂ) u v := by
  subst width
  have ports : segmentPorts 0 a (a+b) (by omega) = Fin.castAddEmb b := by
    apply Function.Embedding.ext
    intro i
    exact Fin.ext (Nat.zero_add _)
  rw [ports]
  exact congrFun (congrFun (localizeMatrix_castAdd_submatrix_append (b := b) table) (x,u)) (y,v)

private theorem localize_at_suffix {a b width : ℕ} (h : a+b = width)
    (table : Matrix (K b) (K b) ℂ) (x y : K a) (u v : K b) :
    localizeMatrix (segmentPorts a b width (by omega)) table (appendWord h (x,u)) (appendWord h (y,v)) =
      (1 : Matrix (K a) (K a) ℂ) x y * table u v := by
  subst width
  have ports : segmentPorts a b (a+b) (by omega) = Fin.natAddEmb a := by
    apply Function.Embedding.ext
    intro i
    rfl
  rw [ports]
  exact congrFun (congrFun (localizeMatrix_natAdd_submatrix_append (a := a) table) (x,u)) (y,v)

private def crossingAt (S : CodeDiagramSeed I) (m n : ℕ) {width : ℕ} (h : m+n = width) :
    Matrix (K width) (K width) ℂ :=
  (S.wordCrossing m n).submatrix
    (appendWord (show n+m = width by omega)).symm (appendWord h).symm

private theorem crossingAt_read (S : CodeDiagramSeed I) {m n width : ℕ} (h : m+n = width)
    (a : K m) (b : K n) (c : K n) (d : K m) :
    crossingAt S m n h (appendWord (show n+m = width by omega) (c,d)) (appendWord h (a,b)) =
      S.wordCrossing m n (c,d) (a,b) := by
  simp only [crossingAt,Matrix.submatrix_apply,Equiv.symm_apply_apply]

private theorem crossingAt_adjoint (S : CodeDiagramSeed I) (self : S.exchangeᴴ = S.exchange)
    {m n width : ℕ} (h : m+n = width) :
    (crossingAt S m n h)ᴴ = crossingAt S n m (by omega : n+m = width) := by
  simp only [crossingAt,Matrix.conjTranspose_submatrix,← S.wordCrossing_reverse self]

omit [Fintype I] [DecidableEq I] in
private theorem appendWord_assoc {a b n width : ℕ} (h : (a+b)+n = width) (u : K a) (v : K b) (x : K n) :
    appendWord h (Fin.append u v,x) = appendWord (show a+(b+n) = width by omega) (u,Fin.append v x) := by
  rw [appendWord_asFunction,appendWord_asFunction,Fin.append_assoc]
  rfl

omit [Fintype I] [DecidableEq I] in
private theorem appendWord_rebaseSuffix {a b c width : ℕ} (h : a+b = width) (len : c = b)
    (x : K a) (y : K c) :
    appendWord h (x,y ∘ Fin.cast len.symm) = appendWord (show a+c = width by omega) (x,y) := by
  subst c
  rfl

omit [Fintype I] [DecidableEq I] in
private theorem appendWord_rebasePrefix {a b c width : ℕ} (h : a+b = width) (len : c = a)
    (x : K c) (y : K b) :
    appendWord h (x ∘ Fin.cast len.symm,y) = appendWord (show c+b = width by omega) (x,y) := by
  subst c
  rfl

private theorem crossingAt_add_left (S : CodeDiagramSeed I) (a b n : ℕ) {width : ℕ}
    (whole : (a+b)+n = width) :
    crossingAt S (a+b) n whole =
      localizeMatrix (segmentPorts 0 (a+n) width (by omega)) (crossingAt S a n rfl) *
      localizeMatrix (segmentPorts a (b+n) width (by omega)) (crossingAt S b n rfl) := by
  let inWord := ((Fin.appendEquiv a b).prodCongr (Equiv.refl (K n))).trans (appendWord (I := I) whole)
  let outWord := ((Equiv.refl (K n)).prodCongr (Fin.appendEquiv a b)).trans
    (appendWord (I := I) (show n+(a+b) = width by omega))
  let midWord := ((Equiv.refl (K a)).prodCongr (appendWord (I := I) (show n+b = b+n by omega))).trans
    (appendWord (I := I) (show a+(b+n) = width by omega))
  let left := localizeMatrix (segmentPorts 0 (a+n) width (by omega)) (crossingAt S a n rfl)
  let right := localizeMatrix (segmentPorts a (b+n) width (by omega)) (crossingAt S b n rfl)
  have before : (crossingAt S (a+b) n whole).submatrix outWord inWord =
      successiveCablePassage (S.wordCrossing a n) (S.wordCrossing b n) := by
    ext ⟨x,u,v⟩ ⟨⟨i,j⟩,y⟩
    change crossingAt S (a+b) n whole (appendWord _ (x,Fin.append u v)) (appendWord whole (Fin.append i j,y)) = _
    rw [crossingAt_read,S.wordCrossing_add_left]
    change successiveCablePassage (S.wordCrossing a n) (S.wordCrossing b n)
      (x,(Fin.appendEquiv a b).symm ((Fin.appendEquiv a b) (u,v)))
      ((Fin.appendEquiv a b).symm ((Fin.appendEquiv a b) (i,j)),y) = _
    simp only [Equiv.symm_apply_apply]
  have readLeft : left.submatrix outWord midWord =
      ((S.wordCrossing a n ⊗ₖ (1 : Matrix (K b) (K b) ℂ)).submatrix
        (Equiv.prodAssoc (K n) (K a) (K b)).symm (Equiv.prodAssoc (K a) (K n) (K b)).symm) := by
    ext ⟨x,u,v⟩ ⟨i,y,j⟩
    change left (appendWord _ (x,Fin.append u v)) (appendWord _ (i,appendWord _ (y,j))) =
      S.wordCrossing a n (x,u) (i,y) * (1 : Matrix (K b) (K b) ℂ) v j
    have out := appendWord_assoc (show (n+a)+b = width by omega) x u v
    have mid := appendWord_assoc (show (a+n)+b = width by omega) i y j
    have rebase : appendWord (show a+(b+n) = width by omega)
        (i,appendWord (show n+b = b+n by omega) (y,j)) =
        appendWord (show a+(n+b) = width by omega) (i,Fin.append y j) :=
      (congrArg (fun t => appendWord (show a+(b+n) = width by omega) (i,t))
        (appendWord_asFunction (Nat.add_comm n b) y j)).trans
        (appendWord_rebaseSuffix (show a+(b+n) = width by omega) (Nat.add_comm n b) i (Fin.append y j))
    rw [rebase,← out,← mid]
    change localizeMatrix (segmentPorts 0 (a+n) width _) (crossingAt S a n rfl) _ _ = _
    have prefixRead : appendWord (show (a+n)+b = width by omega)
        (appendWord (show n+a = a+n by omega) (x,u),v) =
        appendWord (show (n+a)+b = width by omega) (Fin.append x u,v) :=
      (congrArg (fun t => appendWord (show (a+n)+b = width by omega) (t,v))
        (appendWord_asFunction (Nat.add_comm n a) x u)).trans
        (appendWord_rebasePrefix (show (a+n)+b = width by omega) (Nat.add_comm n a) (Fin.append x u) v)
    rw [← prefixRead]
    exact (localize_at_prefix (show (a+n)+b = width by omega) (crossingAt S a n rfl)
      (appendWord (Nat.add_comm n a) (x,u)) (appendWord rfl (i,y)) v j).trans
      (congrArg (fun k => k * (1 : Matrix (K b) (K b) ℂ) v j) (crossingAt_read S rfl i y x u))
  have readRight : right.submatrix midWord inWord =
      (((1 : Matrix (K a) (K a) ℂ) ⊗ₖ S.wordCrossing b n).submatrix id (Equiv.prodAssoc (K a) (K b) (K n))) := by
    ext ⟨u,x,v⟩ ⟨⟨i,j⟩,y⟩
    change right (appendWord _ (u,appendWord _ (x,v))) (appendWord whole (Fin.append i j,y)) =
      (1 : Matrix (K a) (K a) ℂ) u i * S.wordCrossing b n (x,v) (j,y)
    rw [appendWord_assoc whole]
    change localizeMatrix (segmentPorts a (b+n) width _) (crossingAt S b n rfl) _ _ = _
    rw [localize_at_suffix]
    exact congrArg (fun k => (1 : Matrix (K a) (K a) ℂ) u i * k) (crossingAt_read S rfl j y x v)
  have all := before.trans ((successiveCablePassage_eq_placements _ _).trans
    ((congrArg₂ (· * ·) readLeft readRight).symm.trans (Matrix.submatrix_mul_equiv left right outWord midWord inWord)))
  ext x y
  obtain ⟨i,rfl⟩ := outWord.surjective x
  obtain ⟨j,rfl⟩ := inWord.surjective y
  exact congrFun (congrFun all i) j

private def orderedBlockSwapAt (m n : ℕ) {width : ℕ} (h : m+n = width) : Perm (Fin width) :=
  (finCongr h).permCongr (orderedBlockSwap m n)

private theorem orderedBlockSwapAt_add_left (a b n : ℕ) {width : ℕ} (whole : (a+b)+n = width) :
    orderedBlockSwapAt (a+b) n whole =
      Perm.viaEmbeddingHom (segmentPorts 0 (a+n) width (by omega)) (orderedBlockSwap a n) *
      Perm.viaEmbeddingHom (segmentPorts a (b+n) width (by omega)) (orderedBlockSwap b n) := by
  subst width
  exact orderedBlockSwap_add_left a b n

private theorem orderedBlockSwapAt_flip {m n width : ℕ} (h : m+n = width) :
    (orderedBlockSwapAt m n h)⁻¹ = orderedBlockSwapAt n m (by omega : n+m = width) := by
  subst width
  exact orderedBlockSwap_flip m n

private theorem placedExchange_onTwo (R : Matrix (Fin 2 → I) (Fin 2 → I) ℂ) :
    placedExchange R (0 : Fin 1) = R := by
  have ports : adjacentWirePorts (0 : Fin 1) = Function.Embedding.refl (Fin 2) := by
    apply Function.Embedding.ext
    intro i
    apply Fin.ext
    change 0+i.val = i.val
    exact Nat.zero_add _
  rw [placedExchange,ports]
  ext x y
  rw [localizeMatrix_apply]
  have off : EqualOffPorts (Function.Embedding.refl (Fin 2)) x y := fun i outside =>
    False.elim (outside ⟨i,rfl⟩)
  rw [ite_eq_left off]
  rfl

private theorem crossingAt_onTwo (S : CodeDiagramSeed I) (square : S.exchange * S.exchange = 1)
    (braid : SatisfiesAdjacentBraid S.exchange) (self : S.exchangeᴴ = S.exchange) :
    crossingAt S 1 1 (rfl : 1+1 = 2) = physicalExchangeRepresentation S.exchange square braid
      (orderedBlockSwap 1 1) := by
  have swap : orderedBlockSwap 1 1 = adjacentSwap (0 : Fin 1) := by decide
  rw [swap,physicalExchangeRepresentation_swap,placedExchange_onTwo]
  change S.crossingMatrix 1 1 = S.exchange
  exact (CodeDiagramWord.matrixRead_singleCrossing S self).symm

private theorem crossingAt_bySplit (S : CodeDiagramSeed I) (square : S.exchange * S.exchange = 1)
    (braid : SatisfiesAdjacentBraid S.exchange) (a b n : ℕ) {width : ℕ} (whole : (a+b)+(n+1) = width+1)
    (left : crossingAt S a (n+1) (rfl : a+(n+1) = (a+n)+1) =
      physicalExchangeRepresentation S.exchange square braid (orderedBlockSwap a (n+1)))
    (right : crossingAt S b (n+1) (rfl : b+(n+1) = (b+n)+1) =
      physicalExchangeRepresentation S.exchange square braid (orderedBlockSwap b (n+1))) :
    crossingAt S (a+b) (n+1) whole =
      physicalExchangeRepresentation S.exchange square braid (orderedBlockSwapAt (a+b) (n+1) whole) := by
  rw [crossingAt_add_left,left,right,orderedBlockSwapAt_add_left,map_mul]
  have leftPlaced := physicalExchangeRepresentation_viaEmbedding (m := a+n) (n := width)
    S.exchange square braid (segmentPorts 0 ((a+n)+1) (width+1) (by omega))
    (segmentPorts_consecutive 0 _) (orderedBlockSwap a (n+1))
  have rightPlaced := physicalExchangeRepresentation_viaEmbedding (m := b+n) (n := width)
    S.exchange square braid (segmentPorts a ((b+n)+1) (width+1) (by omega))
    (segmentPorts_consecutive a _) (orderedBlockSwap b (n+1))
  exact (congrArg₂ (· * ·) leftPlaced rightPlaced).symm

private theorem crossingAt_byRepresentation (S : CodeDiagramSeed I) (square : S.exchange * S.exchange = 1)
    (braid : SatisfiesAdjacentBraid S.exchange) (self : S.exchangeᴴ = S.exchange) (m n : ℕ) :
    crossingAt S (m+1) (n+1) (rfl : (m+1)+(n+1) = ((m+1)+n)+1) =
      physicalExchangeRepresentation S.exchange square braid (orderedBlockSwap (m+1) (n+1)) := by
  have oneRight (p : ℕ) :
      crossingAt S (p+1) 1 (rfl : (p+1)+1 = (p+1)+1) =
        physicalExchangeRepresentation S.exchange square braid (orderedBlockSwap (p+1) 1) := by
    induction p with
    | zero => exact crossingAt_onTwo S square braid self
    | succ p ih =>
      exact crossingAt_bySplit S square braid (p+1) 1 0 rfl ih (crossingAt_onTwo S square braid self)
  have oneLeft :
      crossingAt S 1 (n+1) (rfl : 1+(n+1) = (1+n)+1) =
        physicalExchangeRepresentation S.exchange square braid (orderedBlockSwap 1 (n+1)) := by
    have h : (n+1)+1 = (1+n)+1 := by omega
    have longer : crossingAt S (n+1) 1 h =
        physicalExchangeRepresentation S.exchange square braid (orderedBlockSwapAt (n+1) 1 h) := by
      have extend (w : ℕ) (len : (n+1)+1 = w+1) :
          crossingAt S (n+1) 1 len =
            physicalExchangeRepresentation S.exchange square braid (orderedBlockSwapAt (n+1) 1 len) := by
        have atWidth : w = n+1 := by omega
        subst w
        exact oneRight n
      exact extend (1+n) h
    rw [← crossingAt_adjoint S self h,longer,
      physicalExchangeRepresentation_conjTranspose _ _ _ self,orderedBlockSwapAt_flip h]
    rfl
  induction m with
  | zero => exact oneLeft
  | succ m ih => exact crossingAt_bySplit S square braid (m+1) 1 n rfl ih oneLeft

/-- The homogeneous ordered crossing is the coherent physical
exchange of the two COPY output blocks in their original order. -/
theorem wordCrossing_eq_physicalCableBlockExchange (S : CodeDiagramSeed I)
    (square : S.exchange * S.exchange = 1) (braid : SatisfiesAdjacentBraid S.exchange)
    (self : S.exchangeᴴ = S.exchange) (n : ℕ) :
    S.wordCrossing (n+2) (n+2) = physicalCableBlockExchange (n := n) S.exchange square braid := by
  unfold physicalCableBlockExchange
  rw [← orderedBlockSwap_equalBlocks,← crossingAt_byRepresentation S square braid self (n+1) (n+1)]
  ext ⟨a,b⟩ ⟨c,d⟩
  exact (crossingAt_read S (m := n+2) (n := n+2) rfl c d a b).symm

end SymPlGH.CopyPartition
