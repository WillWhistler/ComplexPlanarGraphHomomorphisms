module

public import SymPlGH.Even.Direct.Route.RouteMirrorLabels
public import SymPlGH.Paper.Section14PlusKeyGateMapReads

/-!
# Replacement by kind in the cups and caps of a crossing

The signature maps of all five constructors are in RouteMirrorLabels. The reader
layer on a non-colour word stays intact. When both orientations of the colour
are dropped, only a layer of identities remains beside the genuine cup or cap.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {n : ℕ} {S S' : CouponSignature n} (P : Fin n → Bool) (lo : Letter → Fin n)
  (lc : ∀ a : Letter, OExpr S [] [lo a, lo (dualLetter a)])
  (lk : ∀ a : Letter, OExpr S [lo (dualLetter a), lo a] [])

private theorem gateDrop_target {u v v' : List (Fin n)} (h : v = v') (e : Expr S u v) :
    readDropK P (SymPlGH.Record.Direct.castTarget h e) =
      SymPlGH.Record.Direct.castTarget h (readDropK P e) := by
  subst h
  rfl

theorem readDropK_wordCup : ∀ w : Word,
    readDropK P (wordCup lo lc w) = wordCup lo (fun a => readDropK P (lc a)) w
  | [] => rfl
  | a :: w => by
    show readDropK P (SymPlGH.Record.Direct.castTarget _ _) = SymPlGH.Record.Direct.castTarget _ _
    rw [gateDrop_target]
    simp only [readDropK, readDropK_wordCup w]

theorem readDropK_wordCap : ∀ w : Word,
    readDropK P (wordCap lo lk w) = wordCap lo (fun a => readDropK P (lk a)) w
  | [] => rfl
  | a :: w => by
    show readDropK P (castSource _ _) = castSource _ _
    rw [readDropK_castSource]
    show castSource _ (Expr.comp _ (readDropK P (castSource _ (wordCap lo lk w)))) = _
    rw [readDropK_castSource, readDropK_wordCap w]
    rfl

theorem gateDrop_both (w : Word) {b : Bool}
    (h : ∀ a ∈ w, P (lo a) = b ∧ P (lo (dualLetter a)) = b) :
    (∀ i ∈ (w ++ WordNode.dualWord w).map lo, P i = b) ∧
      (∀ i ∈ (WordNode.dualWord w ++ w).map lo, P i = b) := by
  have hd : ∀ a ∈ WordNode.dualWord w, P (lo a) = b := by
    intro a ha
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp ha
    exact (h z (List.mem_reverse.mp hz)).2
  constructor
  · intro i hi
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hi
    exact (List.mem_append.mp ha).elim (fun h' => (h a h').1) (hd a)
  · intro i hi
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hi
    exact (List.mem_append.mp ha).elim (hd a) (fun h' => (h a h').1)

theorem readDropK_readCup (w : Word)
    (h : ∀ a ∈ w, P (lo a) = false ∧ P (lo (dualLetter a)) = false) :
    readDropK P (readCup lo lc w) = readCup lo (fun a => readDropK P (lc a)) w := by
  rw [readCup, readDropK, readDropK_wordCup, readDropK_readsOn_false P _ (gateDrop_both P lo w h).1]
  rfl

theorem readDropK_readCap (w : Word)
    (h : ∀ a ∈ w, P (lo a) = false ∧ P (lo (dualLetter a)) = false) :
    readDropK P (readCap lo lk w) = readCap lo (fun a => readDropK P (lk a)) w := by
  rw [readCap, readDropK, readDropK_wordCap, readDropK_readsOn_false P _ (gateDrop_both P lo w h).2]
  rfl

theorem readDropK_wordCapAt (rail : Letter → Bool) (w : Word)
    (h : ∀ a ∈ w, P (lo a) = false ∧ P (lo (dualLetter a)) = false) :
    readDropK P (wordCapAt lo lk rail w) = wordCapAt lo (fun a => readDropK P (lk a)) rail w := by
  unfold wordCapAt
  split_ifs
  · exact readDropK_wordCap P lo lk w
  · exact readDropK_readCap P lo lk w h

theorem readDropK_readCup_true (w : Word)
    (h : ∀ a ∈ w, P (lo a) = true ∧ P (lo (dualLetter a)) = true) :
    readDropK P (readCup lo lc w) =
      Expr.comp (wordCup lo (fun a => readDropK P (lc a)) w) (idsLike _) := by
  rw [readCup, readDropK, readDropK_wordCup, readDropK_readsOn_true P _ (gateDrop_both P lo w h).1]

theorem readDropK_readCap_true (w : Word)
    (h : ∀ a ∈ w, P (lo a) = true ∧ P (lo (dualLetter a)) = true) :
    readDropK P (readCap lo lk w) =
      Expr.comp (idsLike _) (wordCap lo (fun a => readDropK P (lk a)) w) := by
  rw [readCap, readDropK, readDropK_wordCap, readDropK_readsOn_true P _ (gateDrop_both P lo w h).2]

theorem readDropK_readCup_colour (c : Letter)
    (hp : P (lo c) = true) (hd : P (lo (dualLetter c)) = true) :
    readDropK P (readCup lo lc [c]) =
      Expr.comp (wordCup lo (fun a => readDropK P (lc a)) [c]) (idsLike _) :=
  readDropK_readCup_true P lo lc [c] (by simpa using And.intro hp hd)

theorem readDropK_readCap_colour (c : Letter)
    (hp : P (lo c) = true) (hd : P (lo (dualLetter c)) = true) :
    readDropK P (readCap lo lk [c]) =
      Expr.comp (idsLike _) (wordCap lo (fun a => readDropK P (lk a)) [c]) :=
  readDropK_readCap_true P lo lk [c] (by simpa using And.intro hp hd)

theorem readDropK_wordCapAt_colour (c : Letter)
    (hp : P (lo c) = true) (hd : P (lo (dualLetter c)) = true) :
    readDropK P (wordCapAt lo lk (fun _ => false) [c]) =
      Expr.comp (idsLike _) (wordCap lo (fun a => readDropK P (lk a)) [c]) := by
  rw [wordCapAt_noRail, readDropK_readCap_colour P lo lk c hp hd]

section Datum

variable {L : ExactFieldPresentation} {R : RecordDatum L}
  (P : Fin R.letters → Bool) (lo : Letter → Fin R.letters)
  (hd : ∀ a, lo (dualLetter a) = R.dual (lo a))

@[simp] theorem readDropK_letterCupOf (a : Letter) :
    readDropK P (letterCupOf lo hd a) = letterCupOf lo hd a := by
  rw [letterCupOf, gateDrop_target, readDropK_castSource, readDropK]

@[simp] theorem readDropK_letterCapOf (a : Letter) :
    readDropK P (letterCapOf lo hd a) = letterCapOf lo hd a := by
  rw [letterCapOf, gateDrop_target, readDropK_castSource, readDropK]

section Mirror

variable {U : CouponSignature R.letters} (f : Fin R.signature.coupons → Fin U.coupons)
  (hin : ∀ k, U.input (f k) = R.signature.input k) (hout : ∀ k, U.output (f k) = R.signature.output k)

theorem mapSig_readDropK_readCup (w : Word)
    (h : ∀ a ∈ w, P (lo a) = false ∧ P (lo (dualLetter a)) = false) :
    Expr.mapSig f hin hout (readDropK P (readCup lo (letterCupOf lo hd) w)) =
      readCup lo (fun a => Expr.mapSig f hin hout (letterCupOf lo hd a)) w := by
  rw [readDropK_readCup P lo _ w h, mapSig_readCup]
  simp only [readDropK_letterCupOf]

theorem mapSig_readDropK_wordCapAt (rail : Letter → Bool) (w : Word)
    (h : ∀ a ∈ w, P (lo a) = false ∧ P (lo (dualLetter a)) = false) :
    Expr.mapSig f hin hout (readDropK P (wordCapAt lo (letterCapOf lo hd) rail w)) =
      wordCapAt lo (fun a => Expr.mapSig f hin hout (letterCapOf lo hd a)) rail w := by
  rw [readDropK_wordCapAt P lo _ rail w h, mapSig_wordCapAt]
  simp only [readDropK_letterCapOf]

theorem mapSig_readDropK_readCup_colour (c : Letter)
    (hp : P (lo c) = true) (hd' : P (lo (dualLetter c)) = true) :
    Expr.mapSig f hin hout (readDropK P (readCup lo (letterCupOf lo hd) [c])) =
      Expr.comp (wordCup lo (fun a => Expr.mapSig f hin hout (letterCupOf lo hd a)) [c]) (idsLike _) := by
  rw [readDropK_readCup_colour P lo _ c hp hd', Expr.mapSig, mapSig_wordCup, mapSig_idsLike]
  simp only [readDropK_letterCupOf]

theorem mapSig_readDropK_wordCapAt_colour (c : Letter)
    (hp : P (lo c) = true) (hd' : P (lo (dualLetter c)) = true) :
    Expr.mapSig f hin hout (readDropK P (wordCapAt lo (letterCapOf lo hd) (fun _ => false) [c])) =
      Expr.comp (idsLike _) (wordCap lo (fun a => Expr.mapSig f hin hout (letterCapOf lo hd a)) [c]) := by
  rw [readDropK_wordCapAt_colour P lo _ c hp hd', Expr.mapSig, mapSig_wordCap, mapSig_idsLike]
  simp only [readDropK_letterCapOf]

end Mirror
end Datum



end SymPlGH.Paper.Section14Record
