module

public import SymPlGH.Problem.NativeCheckerboard.NativeCheckerboardSiteWireNumbers
public import SymPlGH.Problem.NativeSeam.NativeSeamRosterNames

/-!
# Name every occurrence of the placed checkerboard site

The roster begins at the root. Each split is immediately followed
by its head, and the last head reads the remaining work pair.
Every atom uses its original graph, port numbering and mark words.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.TwoSorted MarkedRectangularOperator NativeRailPiece SymPlGH.Record.CheckerboardBodyWire
open CheckerboardSiteCouponMenu
open scoped Matrix

/-- The root, the successive split/head pairs, and the last head. -/
abbrev CheckerboardSiteCoupon (n : ℕ) := Fin 1 ⊕ ((Fin n × Bool) ⊕ Fin 1)

namespace CheckerboardSiteCoupon

variable {n : ℕ}

/-- The width of a coupon. -/
def width : CheckerboardSiteCoupon n → ℕ
  | .inl _ => 3
  | .inr (.inl (_,false)) => 6
  | .inr (.inl (_,true)) => 5
  | .inr (.inr _) => 5

/-- The ports of a coupon. -/
abbrev Port (c : CheckerboardSiteCoupon n) := Fin (width c)

/-- The wire at a port of a coupon, if any. -/
def role : (c : CheckerboardSiteCoupon n) → Port c → Option (CheckerboardBodyWire n)
  | .inl _, p => ![none,some (work 0 0),some (work 0 1)] p
  | .inr (.inl (i,false)), p =>
    ![some (work i.castSucc 1),some (work i.castSucc 0),some (feed i 0),some (feed i 1),
      some (work i.succ 0),some (work i.succ 1)] p
  | .inr (.inl (i,true)), p =>
    ![some (feed i 1),some (feed i 0),some (output i.castSucc 0),some (output i.castSucc (0 : Fin 2).succ),
      some (output i.castSucc (1 : Fin 2).succ)] p
  | .inr (.inr _), p =>
    ![some (work (Fin.last n) 1),some (work (Fin.last n) 0),some (output (Fin.last n) 0),
      some (output (Fin.last n) (0 : Fin 2).succ),some (output (Fin.last n) (1 : Fin 2).succ)] p

abbrev WireShore (side : Bool) (w : Option (CheckerboardBodyWire n)) :=
  shoreSide (rootedNumber side n w)

def word_nativeCheckerboardSiteRosterNames (side : Bool) : (c : CheckerboardSiteCoupon n) → Port c → Bool
  | .inl _ => operatorContour (fun _ : Fin 1 => side) (checkerboardTailShore side)
  | .inr (.inl (_,false)) => operatorContour (checkerboardTailShore side)
      (Fin.append (checkerboardTailShore side) (checkerboardTailShore side))
  | .inr (.inl (_,true)) => operatorContour (checkerboardTailShore side) (checkerboardAtomShore side false)
  | .inr (.inr _) => operatorContour (checkerboardTailShore side) (checkerboardAtomShore side false)

theorem role_shore (side : Bool) (c : CheckerboardSiteCoupon n) :
    word_nativeCheckerboardSiteRosterNames side c = WireShore side ∘ role c := by
  funext i
  cases side <;> rcases c with _ | (⟨j,_ | _⟩ | _) <;> fin_cases i <;> rfl

/-- Physical coupon order in the emitted root/split/head list. -/
def order (n : ℕ) : Fin (1+(n*2+1)) ≃ CheckerboardSiteCoupon n :=
  (finSumFinEquiv : Fin 1 ⊕ Fin (n*2+1) ≃ Fin (1+(n*2+1))).symm.trans
    ((Equiv.refl (Fin 1)).sumCongr
      ((finSumFinEquiv : Fin (n*2) ⊕ Fin 1 ≃ Fin (n*2+1)).symm.trans
        (((finProdFinEquiv : Fin n × Fin 2 ≃ Fin (n*2)).symm.trans
          ((Equiv.refl (Fin n)).prodCongr finTwoEquiv)).sumCongr (Equiv.refl (Fin 1)))))

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side : Bool}
    {grade leaf : R.PortCurrent} (D : CheckerboardSiteCouponMenu R side false grade leaf)

def NativeCheckerboardSiteRosterNames.coupon : (c : CheckerboardSiteCoupon n) → ResidueBoundaryGadget R (word_nativeCheckerboardSiteRosterNames side c)
  | .inl _ => (D.rootAt n).gadget
  | .inr (.inl (i,false)) => (D.splitAt (n-1-i.val)).gadget
  | .inr (.inl (_,true)) => D.head.gadget
  | .inr (.inr _) => D.head.gadget
open NativeCheckerboardSiteRosterNames

/-- The named occurrence is the original marked palette coupon
at its literal position in the enclosing site. -/
def pieces (c : CheckerboardSiteCoupon n) :
    NativeOrderedRailPiece R (Port c) (WireShore side ∘ role c) :=
  NativeOrderedRailPiece.nameSockets (coupon D c) (Equiv.refl _) (role_shore side c)

/-- The roster names of the site. -/
def names (n : ℕ) : NativeSeamRosterNames (role (n := n)) (WireShore side) (pieces D) where
  count := 1+(n*2+1)
  coupon := order n
  shared := checkerboardLocalSiteCounts side n
  wire := rootedNumber side n
  wire_shore _ := rfl
  logical c := Equiv.refl (Port c)

private theorem occurrence_asList {k : ℕ} {word shore : Fin k → Bool} (G : ResidueBoundaryGadget R word)
    (address : Fin k → TemplateSocket) (typed : word = shore ∘ Equiv.refl (Fin k)) :
    (NativeOrderedRailPiece.nameSockets G (Equiv.refl (Fin k)) typed).templateOccurrence (Equiv.refl (Fin k)) address =
      checkerboardSiteCouponAt P (readCoupon G) (List.ofFn address) := by
  have numberWord : List.ofFn (Fin.val : Fin k → ℕ) = List.range k := by
    rw [List.ofFn_eq_map,List.map_coe_finRange_eq_range]
  apply Prod.ext
  · exact NativeOrderedRailPiece.nameSockets_input G (Equiv.refl (Fin k)) typed
  · have read := NativeOrderedRailPiece.nameSockets_templateInput G (Equiv.refl (Fin k)) typed
        (Equiv.refl (Fin k)) address (0,0)
    refine (congrArg (fun t => t.2.1) read).trans ?_
    rw [Equiv.self_trans_symm]
    change (List.ofFn (localSocketNumber ∘ G.ports),(List.ofFn Fin.val,List.ofFn address)) =
      (List.ofFn (localSocketNumber ∘ G.ports),(List.range (List.ofFn address).length,List.ofFn address))
    rw [numberWord,List.length_ofFn]

private theorem literal (c : CheckerboardSiteCoupon n) :
    (names D n).literalTemplate c = checkerboardSiteCouponAt P (readCoupon (coupon D c))
      (List.ofFn (rootedAddress side n ∘ role c)) :=
  occurrence_asList (coupon D c) (rootedAddress side n ∘ role c) (role_shore side c)

/-- The literal template of the root entry of the site roster is the coupon template of the root
    gadget at the root addresses. -/
theorem root_template (i : Fin 1) :
    (names D n).literalTemplate (.inl i) = checkerboardSiteCouponAt P (readCoupon (D.rootAt n).gadget)
      (checkerboardLocalRootAddresses side n) := by
  rw [literal]
  exact congrArg (checkerboardSiteCouponAt P _) (rootedAddress_rootWord side n)

/-- At the `i`-th split occurrence, the roster names carry the site coupon template read from the
    split gadget at position `n - 1 - i`, placed at the local split addresses of `i`. -/
theorem split_template (i : Fin n) :
    (names D n).literalTemplate (.inr (.inl (i,false))) =
      checkerboardSiteCouponAt P (readCoupon (D.splitAt (n-1-i.val)).gadget)
        (checkerboardLocalSplitAddresses side n i.val) := by
  rw [literal]
  exact congrArg (checkerboardSiteCouponAt P _) (rootedAddress_splitWord side n i)

/-- At the `i`-th head occurrence, the roster names carry the site coupon template read from the
    head gadget, placed at the local head addresses of `i`. -/
theorem head_template (i : Fin n) :
    (names D n).literalTemplate (.inr (.inl (i,true))) =
      checkerboardSiteCouponAt P (readCoupon D.head.gadget) (checkerboardLocalHeadAddresses side false n i.val) := by
  rw [literal]
  exact congrArg (checkerboardSiteCouponAt P _) (rootedAddress_headWord_fromSplit side n i)

/-- At the last head occurrence, the roster names carry the site coupon template read from the head
    gadget, placed at the last local head addresses. -/
theorem last_head_template (i : Fin 1) :
    (names D n).literalTemplate (.inr (.inr i)) =
      checkerboardSiteCouponAt P (readCoupon D.head.gadget) (checkerboardLocalHeadAddresses side true n n) := by
  rw [literal]
  exact congrArg (checkerboardSiteCouponAt P _) (rootedAddress_lastHeadWord side n)

end CheckerboardSiteCoupon
end SymPlGH.Record
