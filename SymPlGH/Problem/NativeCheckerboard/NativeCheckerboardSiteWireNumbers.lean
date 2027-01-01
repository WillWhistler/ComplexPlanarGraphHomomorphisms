module

public import SymPlGH.Problem.NativeCheckerboard.NativeCheckerboardBodyWireRoles
public import SymPlGH.Problem.NativeCheckerboard.NativeCheckerboardSiteLayout

/-!
# Exact shared numbers of the printed checkerboard site

The fine-colour input, signed arm outputs, face rails, work
pairs and head feeds occupy consecutive ranges on their own
shores. The name equivalence enumerates exactly those ranges.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record.CheckerboardBodyWire

open SymPlGH.TwoSorted NativeRailPiece

abbrev Pair_nativeCheckerboardSiteWireNumbers (n : ℕ) := Fin n × Fin 2
abbrev NativeCheckerboardSiteWireNumbers.Front (n : ℕ) := Fin 1 ⊕ Fin (n+1)
open NativeCheckerboardSiteWireNumbers
abbrev NativeCheckerboardSiteWireNumbers.Work (n : ℕ) := Pair_nativeCheckerboardSiteWireNumbers (n+1) ⊕ Pair_nativeCheckerboardSiteWireNumbers n
abbrev Bands (n : ℕ) := Front n ⊕ (Pair_nativeCheckerboardSiteWireNumbers (n+1) ⊕ Work n)

def NativeCheckerboardSiteWireNumbers.bands (n : ℕ) : Option (CheckerboardBodyWire n) ≃ Bands n where
  toFun
    | none => .inl (.inl 0)
    | some (.inl (i,j)) => Fin.cases (.inl (.inr i)) (fun k => .inr (.inl (i,k))) j
    | some (.inr (.inl p)) => .inr (.inr (.inl p))
    | some (.inr (.inr p)) => .inr (.inr (.inr p))
  invFun
    | .inl (.inl _) => none
    | .inl (.inr i) => some (output i 0)
    | .inr (.inl (i,k)) => some (output i k.succ)
    | .inr (.inr (.inl p)) => some (Sum.inr (Sum.inl p))
    | .inr (.inr (.inr p)) => some (Sum.inr (Sum.inr p))
  left_inv := by
    rintro (_ | (⟨i,j⟩ | (p | p)))
    · rfl
    · refine Fin.cases ?_ (fun k => ?_) j
      · rfl
      · simp only [Fin.cases_succ,output]
    · rfl
    · rfl
  right_inv := by
    rintro ((j | i) | (⟨i,k⟩ | (p | p)))
    · have zero : j = 0 := Fin.eq_zero j
      subst j
      rfl
    · rfl
    · simp only [Fin.cases_succ,output]
    · rfl
    · rfl

def NativeCheckerboardSiteWireNumbers.pairNumber (n : ℕ) : Pair_nativeCheckerboardSiteWireNumbers n ≃ Fin (n+n) :=
  finProdFinEquiv.trans (finCongr (by omega))

private theorem pairNumber_val (n : ℕ) (i : Fin n) (j : Fin 2) :
    (pairNumber n (i,j)).val = i.val+i.val+j.val := by
  simp only [pairNumber,Equiv.trans_apply,finCongr_apply,Fin.val_cast,finProdFinEquiv_apply_val]
  omega

abbrev frontSize (n : ℕ) := 1+(n+1)
abbrev armRails (n : ℕ) := (n+1)+(n+1)
abbrev feedSize (n : ℕ) := n+n

def workNumbers (n : ℕ) : Work n ≃ Fin (armRails n + feedSize n) :=
  ((pairNumber (n+1)).sumCongr (pairNumber n)).trans finSumFinEquiv

def leftBands (n : ℕ) : Bands n ≃ Fin (frontSize n + (armRails n + (armRails n + feedSize n))) :=
  (finSumFinEquiv.sumCongr (((pairNumber (n+1)).sumCongr (workNumbers n)).trans finSumFinEquiv)).trans
    finSumFinEquiv

def separateFaces (n : ℕ) : Bands n ≃ Pair_nativeCheckerboardSiteWireNumbers (n+1) ⊕ (Front n ⊕ Work n) :=
  ((Equiv.sumAssoc (Front n) (Pair_nativeCheckerboardSiteWireNumbers (n+1)) (Work n)).symm.trans
    ((Equiv.sumComm (Front n) (Pair_nativeCheckerboardSiteWireNumbers (n+1))).sumCongr (Equiv.refl (Work n)))).trans
      (Equiv.sumAssoc (Pair_nativeCheckerboardSiteWireNumbers (n+1)) (Front n) (Work n))

def rightBands (n : ℕ) : Bands n ≃ Fin (armRails n) ⊕ Fin (frontSize n + (armRails n + feedSize n)) :=
  (separateFaces n).trans ((pairNumber (n+1)).sumCongr
    ((finSumFinEquiv.sumCongr (workNumbers n)).trans finSumFinEquiv))

theorem NativeCheckerboardSiteWireNumbers.leftCount (n : ℕ) :
    frontSize n + (armRails n + (armRails n + feedSize n)) = (checkerboardLocalSiteCounts false n).1 := by
  change 1+(n+1)+(((n+1)+(n+1))+(((n+1)+(n+1))+(n+n))) =
    (1+(n+1)+((n+1)+(n+1)))+((n+1)+(n+1))+(n+n)
  omega

theorem NativeCheckerboardSiteWireNumbers.rightCount (n : ℕ) :
    frontSize n + (armRails n + feedSize n) = (checkerboardLocalSiteCounts true n).2 := by
  change 1+(n+1)+(((n+1)+(n+1))+(n+n)) = (1+(n+1)+0)+((n+1)+(n+1))+(n+n)
  omega

/-- Every shared name of the numbered site belongs to one literal
port interval, including the separate input point. -/
def rootedNumber (side : Bool) (n : ℕ) : Option (CheckerboardBodyWire n) ≃
    Fin (checkerboardLocalSiteCounts side n).1 ⊕ Fin (checkerboardLocalSiteCounts side n).2 :=
  (bands n).trans (match side with
    | false => (leftBands n).trans ((finCongr (leftCount n)).trans (Equiv.sumEmpty _ (Fin 0)).symm)
    | true => (rightBands n).trans ((Equiv.refl _).sumCongr (finCongr (rightCount n))))

/-- Read the shore and its literal number from the rooted chart. -/
def rootedAddress (side : Bool) (n : ℕ) (w : Option (CheckerboardBodyWire n)) : TemplateSocket :=
  (rootedNumber side n w).elim (fun i => (false,i.val)) (fun i => (true,i.val))

/-- The root position has rooted address `(side, 0)`. -/
@[simp] theorem rootedAddress_root (side : Bool) (n : ℕ) : rootedAddress side n none = (side,0) := by
  cases side <;> rfl

/-- The signed output wire of triple `i` has rooted address `(side, i+1)`. -/
@[simp] theorem rootedAddress_signed (side : Bool) (n : ℕ) (i : Fin (n+1)) :
    rootedAddress side n (some (output i 0)) = (side,i.val+1) := by
  cases side <;> exact congrArg (fun z => (_,z)) (Nat.add_comm 1 i.val)

/-- The face output wire `j+1` of triple `i` has a left address at offset `2i + j` within its face
    block. -/
@[simp] theorem rootedAddress_face (side : Bool) (n : ℕ) (i : Fin (n+1)) (j : Fin 2) :
    rootedAddress side n (some (output i j.succ)) =
      (false,(if side then 0 else 1+(n+1))+(i.val+i.val)+j.val) := by
  have pair := pairNumber_val (n+1) i j
  cases side
  · change (false,frontSize n + (pairNumber (n+1) (i,j)).val) = _
    rw [pair]
    apply congrArg (fun z => (false,z))
    simp only [frontSize,Bool.false_eq_true,ite_false]
    omega
  · change (false,(pairNumber (n+1) (i,j)).val) = _
    rw [pair]
    simp only [ite_true,zero_add]

abbrev workStart (side : Bool) (n : ℕ) :=
  1+(n+1)+(if side then 0 else (n+1)+(n+1))

/-- Work wire `(i, j)` has rooted address `(side, workStart + 2i + j)`. -/
@[simp] theorem rootedAddress_work (side : Bool) (n : ℕ) (i : Fin (n+1)) (j : Fin 2) :
    rootedAddress side n (some (work i j)) = (side,workStart side n+(i.val+i.val)+j.val) := by
  have pair := pairNumber_val (n+1) i j
  cases side
  · change (false,frontSize n + (armRails n + (pairNumber (n+1) (i,j)).val)) = _
    rw [pair]
    apply congrArg (fun z => (false,z))
    simp only [workStart,Bool.false_eq_true,ite_false,frontSize,armRails]
    omega
  · change (true,frontSize n + (pairNumber (n+1) (i,j)).val) = _
    rw [pair]
    apply congrArg (fun z => (true,z))
    simp only [workStart,ite_true,frontSize]
    omega

/-- Feed wire `(i, j)` has rooted address `(side, workStart + armRails + 2i + j)`. -/
@[simp] theorem rootedAddress_feed (side : Bool) (n : ℕ) (i : Fin n) (j : Fin 2) :
    rootedAddress side n (some (feed i j)) = (side,workStart side n+armRails n+(i.val+i.val)+j.val) := by
  have pair := pairNumber_val n i j
  cases side
  · change (false,frontSize n + (armRails n + (armRails n + (pairNumber n (i,j)).val))) = _
    rw [pair]
    apply congrArg (fun z => (false,z))
    simp only [workStart,Bool.false_eq_true,ite_false,frontSize,armRails]
    omega
  · change (true,frontSize n + (armRails n + (pairNumber n (i,j)).val)) = _
    rw [pair]
    apply congrArg (fun z => (true,z))
    simp only [workStart,ite_true,frontSize,armRails]
    omega

/-- The prescribed root uses the fine-colour point and the
first carried pair, in that order. -/
theorem rootedAddress_rootWord (side : Bool) (n : ℕ) :
    [rootedAddress side n none,rootedAddress side n (some (work 0 0)),
      rootedAddress side n (some (work 0 1))] = checkerboardLocalRootAddresses side n := by
  simp only [rootedAddress_root,rootedAddress_work,Fin.val_zero,add_zero]
  rfl

/-- The written split joins the carried input twice, in reverse,
then prints its forward head feed and next carried pair. -/
theorem rootedAddress_splitWord (side : Bool) (n : ℕ) (i : Fin n) :
    [rootedAddress side n (some (work i.castSucc 1)),rootedAddress side n (some (work i.castSucc 0)),
      rootedAddress side n (some (feed i 0)),rootedAddress side n (some (feed i 1)),
      rootedAddress side n (some (work i.succ 0)),rootedAddress side n (some (work i.succ 1))] =
      checkerboardLocalSplitAddresses side n i.val := by
  simp only [rootedAddress_work,rootedAddress_feed,Fin.val_castSucc,Fin.val_succ]
  rfl

/-- The head fed by a split uses the feed pair, then the signed
slot and the two face rails in the literal order of the writer. -/
theorem rootedAddress_headWord_fromSplit (side : Bool) (n : ℕ) (i : Fin n) :
    [rootedAddress side n (some (feed i 1)),rootedAddress side n (some (feed i 0)),
      rootedAddress side n (some (output i.castSucc 0)),rootedAddress side n (some (output i.castSucc (0 : Fin 2).succ)),
      rootedAddress side n (some (output i.castSucc (1 : Fin 2).succ))] =
      checkerboardLocalHeadAddresses side false n i.val := by
  simp only [rootedAddress_feed,rootedAddress_signed,rootedAddress_face,Fin.val_castSucc]
  rfl

/-- The last head uses the last carried pair directly. -/
theorem rootedAddress_lastHeadWord (side : Bool) (n : ℕ) :
    [rootedAddress side n (some (work (Fin.last n) 1)),rootedAddress side n (some (work (Fin.last n) 0)),
      rootedAddress side n (some (output (Fin.last n) 0)),
      rootedAddress side n (some (output (Fin.last n) (0 : Fin 2).succ)),
      rootedAddress side n (some (output (Fin.last n) (1 : Fin 2).succ))] =
      checkerboardLocalHeadAddresses side true n n := by
  simp only [rootedAddress_work,rootedAddress_signed,rootedAddress_face,Fin.val_last]
  rfl

end SymPlGH.Record.CheckerboardBodyWire
