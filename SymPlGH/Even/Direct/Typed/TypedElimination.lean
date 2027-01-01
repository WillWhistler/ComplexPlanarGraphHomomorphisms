module

public import SymPlGH.Even.Direct.Typed.TypedCoreNodes
public import SymPlGH.Even.Direct.Compile.CompileNetwork
public import SymPlGH.Even.Direct.Typed.TypedDecoProgram
public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkLiftRecs
public import SymPlGH.Evaluation.Odd.Record.Even.EvenStrandCompat

/-!
# The typed elimination

Lemma 13.25 (the typed image of an expression at a right lift, by recursion on the expression);
Lemmas 14.23 and 14.34.

The typed image of the compiled expression of a state (`typedCExpr` at the unit lift) is the elimination of the typed
images of its nodes, over typed ribbons (`typedCExpr_eliminate`).

A node read at a right lift reads each of its ports at the left lift of the port's word, after the words of the ports
to its right (`typedPortRow`). At an untwisted node a rotation moves the right lift by the word of the port it moves,
and the typed node of the rotated node is the rotation of the typed node (`typedNodeAt_rotK`); the two ends of a word
side by side are read at one typed address (`typedPort_mate`, `typedPortRow_mates`).

The typed elimination runs on typed ribbons: the typed copy of a ribbon at a lift (`ribbonPortT`), at the typed copy of
its address at that lift (`typedAddrMap`), so the typed ports of distinct ribbons are distinct whatever the addresses.
Ribbon lifts that type the row of a node fix the lift of the node (`nodeLift`, `LiftsFit`). The lifts are found
backwards: the nodes after the last step have empty rows and the unit lift, and lifts that type the nodes after a step
give lifts that type the nodes before it, the eliminated ribbon at the lift of its two ends (`typedNodeL_fuse_back`,
`typedNodeL_capLoop_back`); the steps of the typed elimination are those of the elimination (`fuseSplit_rename`,
`capSplit_rename`, `typed_elimStep`, `typed_eliminate`). The copies of the empty node at the several lifts are renamed
to one (`CExpr.renameIds`), which keeps the expansion, the turn slots and the anchoring (`expandVars_renameIds`,
`anchoredC_renameIds`). The typed node keeps the occurrences read (`occReadS_typedCExpr`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section TypedRows

variable {L : ExactFieldPresentation} {R₀ R : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters R R₀.letters H) (lo : Letter → Fin R₀.letters)

/-- **The typed ports of a row** at a right lift (Lemma 13.25): each port at the left lift of its word, read at the
right lift after the words of the ports to its right. -/
def typedPortRow (ws : WordProgram) (addr : ℕ → ℕ) : List (ℕ × Bool) → H → List (ℕ × Bool)
  | [], _ => []
  | q :: row, ρ => typedPort T lo ws (portAt addr q)
      (leftLift T.σ ((portWordAt ws (portAt addr q)).map lo) (leftLift T.σ ((rowWord ws addr row).map lo) ρ)) ::
      typedPortRow ws addr row ρ

variable {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}

/-- The output letters of an identity row are the letters of its row word. -/
theorem outLettersC_idRow (X : CompressedExpansion R₀.signature) (ws : WordProgram) (e0 : ℕ) (addr : ℕ → ℕ)
    (he0 : ws.word e0 = []) :
    ∀ row : List (ℕ × Bool),
      outLettersC X ws (idRow (S := R₀.signature) e0 addr row) = (rowWord ws addr row).map X.letterOf
  | [] => by simp [idRow, outLettersC, portWordAt, he0, rowWord]
  | q :: row => by
      simp only [idRow, outLettersC, rowWord_cons, List.map_append]
      rw [outLettersC_idRow X ws e0 addr he0 row]

end TypedRows


section TypedRot

variable {L : ExactFieldPresentation} {R₀ R : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters R R₀.letters H) (lo : Letter → Fin R₀.letters)
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}

omit [Fintype H] in
/-- The permutation of a port word under the typing, by direction. -/
theorem wordPerm_portWordAt (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹) (ws : WordProgram) (a : ℕ)
    (b : Bool) : wordPerm T.σ ((portWordAt ws (a, b)).map lo) =
      if b then (wordPerm T.σ ((ws.word a).map lo))⁻¹ else wordPerm T.σ ((ws.word a).map lo) := by
  cases b
  · rfl
  · exact wordPerm_dualWord hmate _

end TypedRot


section Rename

variable {n : ℕ} {S : CouponSignature n}

/-- **The identities of a compressed expression with renamed ports.** -/
def CExpr.renameIds (r : ℕ × Bool → ℕ × Bool) : CExpr S → CExpr S
  | .identity q => .identity (r q)
  | .comp f g => .comp (CExpr.renameIds r f) (CExpr.renameIds r g)
  | .tensor f g => .tensor (CExpr.renameIds r f) (CExpr.renameIds r g)
  | c => c

variable (X : CompressedExpansion S) (ws : WordProgram) (r : ℕ × Bool → ℕ × Bool)
  (hr : ∀ q, portWordAt ws (r q) = portWordAt ws q)

end Rename


section TypedRotNode

variable {L : ExactFieldPresentation} {R₀ R : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters R R₀.letters H) (lo : Letter → Fin R₀.letters)
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}

end TypedRotNode


section TypedCap

variable {L : ExactFieldPresentation} {R₀ R : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters R R₀.letters H) (lo : Letter → Fin R₀.letters)
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}

end TypedCap

section RenameNodes

variable {n : ℕ} {S : CouponSignature n} (r : ℕ × Bool → ℕ × Bool)

end RenameNodes


section TypedRotK

variable {L : ExactFieldPresentation} {R₀ R : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters R R₀.letters H) (lo : Letter → Fin R₀.letters)
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}

/-- The output letters of a rotated node are the letters of its rotated row. -/
theorem outLettersC_rotNode (X : CompressedExpansion R₀.signature) (ws : WordProgram) (e0 : ℕ) (addr : ℕ → ℕ)
    (he0 : ws.word e0 = []) (p : ℕ × Bool) (row : List (ℕ × Bool)) (c : CExpr R₀.signature) :
    outLettersC X ws (rotNode e0 addr p row c) = (rowWord ws addr (row ++ [p])).map X.letterOf := by
  simp [rotNode, rotateExpr, outLettersC, outLettersC_idRow X ws e0 addr he0 row, rowWord]

end TypedRotK


section LiftPerm

variable {L : ExactFieldPresentation} {R₀ R : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters R R₀.letters H) (lo : Letter → Fin R₀.letters)
/-- The permutation by which `k` rotations move the right lift of a node. -/
def liftPerm (ws : WordProgram) (addr : ℕ → ℕ) : ℕ → List (ℕ × Bool) → H
  | 0, _ => 1
  | _ + 1, [] => 1
  | k + 1, p :: row => liftPerm ws addr k (row ++ [p]) * wordPerm T.σ ((portWordAt ws (portAt addr p)).map lo)


end LiftPerm


section TypedNodes

variable {L : ExactFieldPresentation} {R₀ R : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters R R₀.letters H) (lo : Letter → Fin R₀.letters)
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (I : T.CouponImage mat) (X : CompressedExpansion R₀.signature) (ws : WordProgram) (addr : ℕ → ℕ)
  (r : ℕ × Bool → ℕ × Bool)

end TypedNodes


section TypedFuse

variable {L : ExactFieldPresentation} {R₀ R : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters R R₀.letters H) (lo : Letter → Fin R₀.letters)
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (I : T.CouponImage mat) (X : CompressedExpansion R₀.signature) (ws : WordProgram) (addr : ℕ → ℕ)

end TypedFuse


section TypedFuse2

variable {L : ExactFieldPresentation} {R₀ R : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters R R₀.letters H) (lo : Letter → Fin R₀.letters)
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (I : T.CouponImage mat) (X : CompressedExpansion R₀.signature) (ws : WordProgram) (addr : ℕ → ℕ)
  (r : ℕ × Bool → ℕ × Bool)

end TypedFuse2


section RibbonPorts

variable {H : Type} [Group H] [Fintype H]

/-- **The typed copies of the nodes are distinct.** -/
theorem typedAddr_inj {i i' : ℕ} {l l' : H} (h : typedAddr i l = typedAddr i' l') : i = i' ∧ l = l' :=
  ⟨by rw [← typedAddr_div i l, h, typedAddr_div], by rw [← liftOfIdx_typedAddr i l, h, liftOfIdx_typedAddr]⟩

variable (H) in
/-- **The addresses of the typed ribbons**: the typed copy of a ribbon at a lift lies at the typed copy of its address
at that lift. -/
def typedAddrMap (addr : ℕ → ℕ) (m : ℕ) : ℕ :=
  typedAddr (addr ((m - 1) / Fintype.card H)) (liftOfIdx (H := H) ((m - 1) % Fintype.card H))

/-- The typed address map at a typed address is the typed address of the mapped address. -/
theorem typedAddrMap_typedAddr (addr : ℕ → ℕ) (e : ℕ) (l : H) :
    typedAddrMap H addr (typedAddr e l) = typedAddr (addr e) l := by
  rw [typedAddrMap, typedAddr_div, liftOfIdx_typedAddr]

/-- **The typed port of a ribbon end** at the lift of its ribbon. -/
def ribbonPortT (Λ : ℕ → H) (q : ℕ × Bool) : ℕ × Bool := (typedAddr q.1 (Λ q.1), q.2)

/-- **The typed port of the address of a ribbon end** at the lift of its ribbon. -/
def addrPortT (addr : ℕ → ℕ) (Λ : ℕ → H) (q : ℕ × Bool) : ℕ × Bool := (typedAddr (addr q.1) (Λ q.1), q.2)

end RibbonPorts

section Readdress

variable {n : ℕ} {S : CouponSignature n} (e0 : ℕ) (addr : ℕ → ℕ)

end Readdress

section RowLifts

variable {L : ExactFieldPresentation} {R₀ R : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters R R₀.letters H) (lo : Letter → Fin R₀.letters) (ws : WordProgram) (addr : ℕ → ℕ)

end RowLifts

section TypedRibbonNodes

variable {L : ExactFieldPresentation} {R₀ R : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters R R₀.letters H) (lo : Letter → Fin R₀.letters)
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (I : T.CouponImage mat) (X : CompressedExpansion R₀.signature) (ws : WordProgram) (addr : ℕ → ℕ)
  (r : ℕ × Bool → ℕ × Bool)

end TypedRibbonNodes


section RenamedRows

variable {S' S'' : Type} (tp : ℕ × Bool → ℕ × Bool) (f : List (ℕ × Bool) × S' → S'')

variable {tp}

end RenamedRows


section FuseFront

variable {n : ℕ} {S : CouponSignature n} (e0 : ℕ) (addr : ℕ → ℕ)

/-- **The node of a fusion before the cap**: the two ends of the fused ribbon, then the rest of the second row and the
rest of the first. -/
theorem fuseNodes_front {e : ℕ} {b : Bool} {x y : List (ℕ × Bool) × CExpr S} (hx : (e, b) ∈ x.1)
    (hy : (e, !b) ∈ y.1) :
    (rotK e0 addr ((rotK e0 addr (x.1.idxOf (e, b) + 1) x).1.length - 1)
      ((rotK e0 addr (x.1.idxOf (e, b) + 1) x).1 ++ (rotK e0 addr (y.1.idxOf (e, !b)) y).1,
        CExpr.tensor (rotK e0 addr (x.1.idxOf (e, b) + 1) x).2 (rotK e0 addr (y.1.idxOf (e, !b)) y).2)).1 =
      (e, b) :: (e, !b) :: ((y.1.drop (y.1.idxOf (e, !b) + 1) ++ y.1.take (y.1.idxOf (e, !b))) ++
        (x.1.drop (x.1.idxOf (e, b) + 1) ++ x.1.take (x.1.idxOf (e, b)))) := by
  set Lx := x.1.drop (x.1.idxOf (e, b) + 1) ++ x.1.take (x.1.idxOf (e, b)) with hLx
  set Rr := y.1.drop (y.1.idxOf (e, !b) + 1) ++ y.1.take (y.1.idxOf (e, !b)) with hRr
  have h1 : x.1.rotate (x.1.idxOf (e, b) + 1) = Lx ++ [(e, b)] := by
    rw [← List.rotate_rotate, rotate_idxOf hx]; simp [Lx]
  have h2 : y.1.rotate (y.1.idxOf (e, !b)) = (e, !b) :: Rr := rotate_idxOf hy
  have rows : ((Lx ++ [(e, b)]) ++ ((e, !b) :: Rr)).rotate Lx.length = (e, b) :: (e, !b) :: (Rr ++ Lx) := by
    rw [List.append_assoc, List.singleton_append, List.rotate_append_length_eq]; simp
  rw [rotK_fst, rotK_fst, rotK_fst, h1, h2]
  simpa only [List.length_append, List.length_singleton, Nat.add_sub_cancel] using rows

end FuseFront

section NodeLifts

variable {L : ExactFieldPresentation} {R₀ R : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters R R₀.letters H) (lo : Letter → Fin R₀.letters) (ws : WordProgram) (addr : ℕ → ℕ)

/-- **The lift of a node**: the right lift at which its row is typed by the ribbon lifts (the unit at an empty row). -/
def nodeLift (Λ : ℕ → H) (row : List (ℕ × Bool)) : H :=
  if h : row ≠ [] ∧ ∃ l : H, typedPortRow T lo ws addr row l = row.map (addrPortT addr Λ) then h.2.choose else 1

/-- The node lift of the empty row is one. -/
theorem nodeLift_nil (Λ : ℕ → H) : nodeLift T lo ws addr Λ [] = 1 := by
  simp [nodeLift]

/-- **The row of a node is typed by the ribbon lifts** at the lift of the node. -/
def LiftsFit (Λ : ℕ → H) (row : List (ℕ × Bool)) : Prop :=
  typedPortRow T lo ws addr row (nodeLift T lo ws addr Λ row) = row.map (addrPortT addr Λ)

end NodeLifts

section TypedBack

variable {L : ExactFieldPresentation} {R₀ R : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters R R₀.letters H) (lo : Letter → Fin R₀.letters)
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (I : T.CouponImage mat) (X : CompressedExpansion R₀.signature) (ws : WordProgram) (addr : ℕ → ℕ)
  (r : ℕ × Bool → ℕ × Bool)

end TypedBack


section TypedSteps

variable {L : ExactFieldPresentation} {R₀ R : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters R R₀.letters H) (lo : Letter → Fin R₀.letters)
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (I : T.CouponImage mat) (X : CompressedExpansion R₀.signature) (ws : WordProgram) (addr : ℕ → ℕ)
  (r : ℕ × Bool → ℕ × Bool)

/-- **The nodes of the elimination are good**: their ports distinct and off the empty node, every node untwisted with
the output letters of its row. -/
def NodesGood (e0 : ℕ) (nodes : List (List (ℕ × Bool) × CExpr R₀.signature)) : Prop :=
  (nodes.flatMap Prod.fst).Nodup ∧ ∀ x ∈ nodes, (∀ q ∈ x.1, addr q.1 ≠ e0) ∧
    outLettersC X ws x.2 = (rowWord ws addr x.1).map X.letterOf ∧ wordPerm T.σ ((rowWord ws addr x.1).map lo) = 1

omit [Fintype H] in
/-- The output letters of a capped node are the letters of its row word. -/
theorem outLettersC_capNode (e0 : ℕ) (he0 : ws.word e0 = []) (p' : ℕ × Bool) (row : List (ℕ × Bool))
    (c : CExpr R₀.signature) : outLettersC X ws (capNode e0 addr p' row c) = (rowWord ws addr row).map X.letterOf := by
  simp [capNode, outLettersC, outLettersC_idRow X ws e0 addr he0 row]

end TypedSteps


section RenameInvariance

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {d : ℕ} (code : R.Perms ↪ Fin d)
  (X : CompressedExpansion R.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool) (isStrip : ℕ → Bool)
  (r : ℕ × Bool → ℕ × Bool) (hr : ∀ q, portWordAt ws (r q) = portWordAt ws q)

end RenameInvariance


section OccReads

variable {L : ExactFieldPresentation} {R₀ R : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters R R₀.letters H) (lo : Letter → Fin R₀.letters)
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (I : T.CouponImage mat) (ws : WordProgram) (outP : CExpr R₀.signature → H)
  (carries₀ : Fin R₀.signature.coupons → Bool) (carries : Fin R.signature.coupons → Bool)
  (hcar : ∀ ρ k, carries (I.coupon ρ k) = carries₀ k)

end OccReads

section Examples

variable {L : ExactFieldPresentation} {R₀ R : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters R R₀.letters H) (lo : Letter → Fin R₀.letters) (X : CompressedExpansion R₀.signature)
  (ws : WordProgram) (addr : ℕ → ℕ)

/-- The empty network is good. -/
example (e0 : ℕ) : NodesGood T lo X ws addr e0 [] := ⟨List.nodup_nil, fun _ h => absurd h List.not_mem_nil⟩

/-- An empty row is typed by any ribbon lifts, at the unit lift. -/
example (Λ : ℕ → H) : LiftsFit T lo ws addr Λ [] ∧ nodeLift T lo ws addr Λ [] = 1 :=
  ⟨rfl, nodeLift_nil T lo ws addr Λ⟩

/-- The typed copy of a ribbon lies at the typed copy of its address. -/
example (e : ℕ) (l : H) : typedAddrMap H addr (typedAddr e l) = typedAddr (addr e) l :=
  typedAddrMap_typedAddr addr e l

end Examples

end SymPlGH.Record.Direct
