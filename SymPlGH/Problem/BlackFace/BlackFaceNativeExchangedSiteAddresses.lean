module

public import SymPlGH.Problem.BlackFace.BlackFaceNativeExchangedSiteProgram
public import SymPlGH.Problem.BlackFace.BlackFaceNativeExchangedSiteCycle
public import SymPlGH.Problem.BlackFace.BlackFaceNativeSocketRosterRead

/-!
# The exact shared word at a numbered exchanged site

Each framed address is the address of its actual typed socket in
the plane ribbon map. Repeated visits retain their original names.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Complexity.Structured SymPlGH.TwoSorted
open SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.TwoSorted.NativeRailPiece
open scoped Classical

variable (input : PlaneInput)
    (well : (publicBlockFaceMap input).WellFormed)
    (success : (numberedCheckerboardProgram.run
      (numericCheckerboardTables (publicBlockFaceMap input))).1 = true)
    (seed : PublicBlackDart input) (v : PublicExteriorSite input) (n : ℕ)
    (count : (checkerboardArmWord (checkerboardPrintedSiteRow input v)).length = n+1)

abbrev BlackFaceNativeExchangedSiteAddresses.chart := checkerboardReversedSiteArmOrder input well success v n count
open BlackFaceNativeExchangedSiteAddresses
abbrev BlackFaceNativeExchangedSiteAddresses.word := checkerboardNativeExchangedSiteWord input well success seed v n count
  (chart input well success v n count)
abbrev BlackFaceNativeExchangedSiteAddresses.address (p : CheckerboardSiteRailSlot input v) :=
  checkerboardNativeSharedAddress input success (checkerboardNativeSocketWire input success seed (.inl v) p)

/-- The serializer's socket index in the oriented exterior order
of the native marked circuit. -/
def checkerboardReversedSiteOrder : Fin (0+checkerboardSiteArity n) ≃ CheckerboardSiteRailSlot input v :=
  (finCongr (Nat.zero_add _)).trans (word input well success seed v n count)

private theorem cast_rotate {a b : ℕ} (width : a = b) (i : Fin a) :
    finCongr width (finRotate a i) = finRotate b (finCongr width i) := by
  subst b
  rfl

/-- Follow the positive site rotation through the exact physical index. -/
theorem checkerboardReversedSiteOrder_next (i : Fin (0+checkerboardSiteArity n)) :
    checkerboardReversedSiteOrder input well success seed v n count
        (finRotate (0+checkerboardSiteArity n) i) =
      checkerboardExchangedSiteRotation input success seed v
        (checkerboardReversedSiteOrder input well success seed v n count i) := by
  let cast := finCongr (Nat.zero_add (checkerboardSiteArity n))
  let place := chart input well success v n count
  let W := word input well success seed v n count
  change W (cast (finRotate _ i)) = _
  refine (congrArg W (cast_rotate (Nat.zero_add (checkerboardSiteArity n)) i)).trans ?_
  exact checkerboardNativeExchangedSiteWord_next input well success seed v n count place
    (checkerboardReversedSiteArmOrder_next input well success seed v n count) (cast i)

/-- The first component of the shared native address of a wire is its shore. -/
theorem checkerboardNativeSharedAddress_shore (p : CheckerboardNativeWire input success) :
    (checkerboardNativeSharedAddress input success p).1 = checkerboardNativeWireShore input success p := by
  rcases p with ⟨e,b⟩ | ⟨d,k⟩ <;> simp [checkerboardNativeWireShore,checkerboardBlackSocketAddress]

/-- The named socket has the physical site shore at each arm
and the original left shore at both face rails. -/
theorem checkerboardReversedSiteOrder_typed :
    operatorContour (Fin.elim0 : Fin 0 → Bool) (checkerboardSiteShore (shoreSide v) false n) =
      (fun p => (address input success seed v p).1) ∘ checkerboardReversedSiteOrder input well success seed v n count := by
  funext i
  let cast := finCongr (Nat.zero_add (checkerboardSiteArity n))
  obtain ⟨j,rfl⟩ := cast.symm.surjective i
  have index : cast.symm j = Fin.natAdd 0 j := Fin.ext (by simp [cast])
  have reads : operatorContour (Fin.elim0 : Fin 0 → Bool) (checkerboardSiteShore (shoreSide v) false n)
      (cast.symm j) = checkerboardSiteShore (shoreSide v) false n j :=
    (congrArg _ index).trans (Fin.append_right _ _ _)
  refine reads.trans ?_
  simp only [Function.comp_apply,checkerboardReversedSiteOrder,Equiv.trans_apply,
    show finCongr (Nat.zero_add (checkerboardSiteArity n)) = cast from rfl,Equiv.apply_symm_apply]
  rw [checkerboardNativeSharedAddress_shore]
  obtain ⟨⟨a,k⟩,rfl⟩ := (checkerboardSiteTripleIndex n).surjective j
  rw [checkerboardSiteShore_at_triple]
  refine Fin.cases ?_ (fun rail => ?_) k
  · change checkerboardAtomShore (shoreSide v) false 0 =
      checkerboardNativeWireShore input success (checkerboardSiteSlotWire input success v
        (word input well success seed v n count (checkerboardSiteTripleIndex n (a,0))))
    rw [checkerboardNativeExchangedSiteWord_arm,checkerboardSiteSlotWire_arm_shore]
    rfl
  · change checkerboardAtomShore (shoreSide v) false rail.succ =
      checkerboardNativeWireShore input success (checkerboardSiteSlotWire input success v
        (word input well success seed v n count (checkerboardSiteTripleIndex n (a,rail.succ))))
    rw [checkerboardNativeExchangedSiteWord_leaf]
    have casesRail : ∀ r : Fin 2, r = 0 ∨ r = 1 := by decide
    rcases casesRail rail with rfl | rfl <;> rfl

private theorem addresses_of_triples {A : Type} (read : Fin (checkerboardSiteArity n) → A) :
    List.ofFn read = (List.ofFn fun a : Fin (n+1) =>
      List.ofFn fun k : Fin 3 => read (checkerboardSiteTripleIndex n (a,k))).flatten := by
  have width : checkerboardSiteArity n = (n+1)*3 := (checkerboardSiteArity_eq n).trans (Nat.mul_comm _ _)
  rw [List.ofFn_congr width,List.ofFn_mul]
  apply congrArg List.flatten
  apply List.ofFn_inj.mpr
  funext a
  apply List.ofFn_inj.mpr
  funext k
  apply congrArg read
  apply Fin.ext
  simp only [Fin.val_cast,checkerboardSiteTripleIndex_val]
  omega

/-- The printed program output equals the logical address at each
actual exterior port, in the physical traversal order. -/
theorem checkerboardExchangedSiteAddressesProgram_exact (marks : List ℕ) :
    checkerboardExchangedSiteAddressesProgram.run (checkerboardSiteSocketControl (publicNegativeRoster input)
        (checkerboardPrintedSiteRow input v,marks)) =
      List.ofFn (address input success seed v ∘ checkerboardReversedSiteOrder input well success seed v n count) := by
  rw [checkerboardExchangedSiteAddressesProgram_run,checkerboardExchangedSiteAddresses_control _ _
    (checkerboardPrintedSite_nodup input success v)]
  let printed := checkerboardPrintedSiteRow input v
  let reversed := (checkerboardArmWord printed).reverse
  let sockets := checkerboardSiteFlagSockets (publicNegativeRoster input)
  let physical := address input success seed v
  let site := word input well success seed v n count
  have width : reversed.length = n+1 := List.length_reverse.trans count
  change reversed.flatMap (fun f => sockets f ++ sockets (printed.formPerm.symm f)) =
    List.ofFn (physical ∘ (checkerboardReversedSiteOrder input well success seed v n count))
  calc
    _ = (List.ofFn fun a : Fin (n+1) =>
        sockets (reversed.get (finCongr width.symm a)) ++
          sockets (printed.formPerm.symm (reversed.get (finCongr width.symm a)))).flatten := by
      let emit := fun f => sockets f ++ sockets (printed.formPerm.symm f)
      change (reversed.map emit).flatten = (List.ofFn _).flatten
      rw [List.ofFn_congr width.symm,← List.ofFn_getElem_eq_map]
      apply congrArg List.flatten
      apply List.ofFn_inj.mpr
      funext i
      change emit (reversed.get i) = emit (reversed.get (finCongr width.symm (finCongr width i)))
      exact congrArg (emit ∘ reversed.get) ((finCongr width).symm_apply_apply i).symm
    _ = List.ofFn (physical ∘ site) := by
      rw [addresses_of_triples]
      apply congrArg List.flatten
      apply List.ofFn_inj.mpr
      funext a
      rw [← checkerboardReversedSiteArmOrder_get input well success v n count a]
      let arm := chart input well success v n count a
      let leaf := checkerboardExchangedSiteLeafPair input success seed v well arm
      change sockets (checkerboardArmAt input arm.val) ++ sockets (printed.formPerm.symm (checkerboardArmAt input arm.val)) =
        [physical (site (checkerboardSiteTripleIndex n (a,0))),
          physical (site (checkerboardSiteTripleIndex n (a,(0 : Fin 2).succ))),
          physical (site (checkerboardSiteTripleIndex n (a,(1 : Fin 2).succ)))]
      rw [checkerboardExchangedSiteLeafPair_printedPredecessor input well success seed v arm]
      change checkerboardSiteFlagSockets (publicNegativeRoster input) (checkerboardArmAt input arm.val) ++
          checkerboardSiteFlagSockets (publicNegativeRoster input) (checkerboardLeafAt input leaf.val) = _
      rw [checkerboard_native_site_arm_sockets input success seed v arm,
        checkerboard_native_site_leaf_sockets input success seed v leaf]
      have signed : site (checkerboardSiteTripleIndex n (a,0)) = .inl arm :=
        checkerboardNativeExchangedSiteWord_arm input well success seed v n count _ a
      have black (k : Fin 2) : site (checkerboardSiteTripleIndex n (a,k.succ)) = .inr (leaf,k) :=
        checkerboardNativeExchangedSiteWord_leaf input well success seed v n count _ a k
      rw [signed,black,black]
      rfl
    _ = _ := by
      rw [List.ofFn_congr (Nat.zero_add (checkerboardSiteArity n))]
      apply List.ofFn_inj.mpr
      funext i
      change physical (site i) = physical (site ((finCongr (Nat.zero_add (checkerboardSiteArity n)))
        ((finCongr (Nat.zero_add (checkerboardSiteArity n))).symm i)))
      rw [Equiv.apply_symm_apply]

end SymPlGH.Record
