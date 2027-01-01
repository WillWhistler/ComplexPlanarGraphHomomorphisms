module

public import SymPlGH.Paper.Section14PlusRotSeamLeaves

/-!
# The variables of the transports of the sides of a rotated form in the expansion (Lemma 14.36, with Lemma 14.43)

The transport of a current `M` past a list of ports `D` (`PlusCatalogue.transF`) reads the current after each port:
its variable leaves are the readers of the currents `trF (D.drop m) M`, the port `n - 1` first (`transReads`,
`leaves_transF`). The keys `transFKeys` name them: the reader at the key `.trans i s m` reads the current
`trF (D.drop m) M` (`transFKeys_transReads`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- **The readers of the transport of a current past a list of ports**: the reader of the current after each port, the
last port first. -/
def transReads (M : ℕ) : List (ℕ × Bool) → List (CExpr P.R.signature)
  | [] => []
  | a :: L => transReads M L ++ [.read (P.X.letterOf (Cat.trF ws (a :: L) M, false))]

theorem leaves_transB (a : ℕ × Bool) (M : ℕ) :
    plusVarLeaves (Cat.transB ws a M) = [.read (P.X.letterOf (Cat.trW (portWordAt (Cat.plusProgram ws) a) M, false))] :=
  rfl

/-- **The variable leaves of the transport of a current past a list of ports** are the readers after the ports. -/
theorem leaves_transF (M : ℕ) : ∀ D : List (ℕ × Bool), plusVarLeaves (Cat.transF ws D M) = transReads Cat ws M D
  | [] => rfl
  | [a] => by
      rw [show Cat.transF ws [a] M = Cat.transB ws a M from rfl, leaves_transB]
      rfl
  | a :: b :: L => by
      have ih := leaves_transF M (b :: L)
      have e : Cat.transF ws (a :: b :: L) M = .comp (.tensor (.identity a) (Cat.transF ws (b :: L) M))
          (.tensor (Cat.transB ws a (Cat.trF ws (b :: L) M)) (Cat.idPorts ws (b :: L))) := rfl
      rw [e]
      simp only [plusVarLeaves, ih, leaves_transB, leaves_idPorts, List.nil_append, List.append_nil]
      rfl

/-- **The keys of the transport name its readers**: at a common position the key is `.trans i s (off + m)` and the
reader reads the current `trF (D.drop m) M`. -/
theorem transFKeys_transReads (i : ℕ) (s : Bool) (M : ℕ) :
    ∀ (D : List (ℕ × Bool)) (off t : ℕ) (key : PlusVarKey) (x : CExpr P.R.signature),
      (transFKeys i s off D.length)[t]? = some key → (transReads Cat ws M D)[t]? = some x →
        ∃ m, m < D.length ∧ key = .trans i s (off + m) ∧
          x = .read (P.X.letterOf (Cat.trF ws (D.drop m) M, false))
  | [], _, _, _, _, hk, _ => by simp [transFKeys] at hk
  | a :: L, off, t, key, x, hk, hx => by
      have hlen : (transFKeys i s (off + 1) L.length).length = (transReads Cat ws M L).length := by
        have h1 : ∀ n o, (transFKeys i s o n).length = n := by
          intro n; induction n with
          | zero => intro o; rfl
          | succ n ih => intro o; simp [transFKeys, ih]
        have h2 : ∀ L' : List (ℕ × Bool), (transReads Cat ws M L').length = L'.length := by
          intro L'; induction L' with
          | nil => rfl
          | cons _ _ ih => simp [transReads, ih]
        rw [h1, h2]
      simp only [List.length_cons, transFKeys, transReads] at hk hx
      by_cases ht : t < (transReads Cat ws M L).length
      · rw [List.getElem?_append_left ht] at hx
        rw [List.getElem?_append_left (by rw [hlen]; exact ht)] at hk
        obtain ⟨m, hm, rfl, rfl⟩ := transFKeys_transReads i s M L (off + 1) t key x hk hx
        exact ⟨m + 1, by simp; omega, by rw [show off + 1 + m = off + (m + 1) by omega], rfl⟩
      · rw [List.getElem?_append_right (by omega)] at hx
        rw [List.getElem?_append_right (by rw [hlen]; omega), hlen] at hk
        rcases h : t - (transReads Cat ws M L).length with _ | n
        · rw [h] at hk hx
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hk hx
          subst hk hx
          exact ⟨0, by simp, by simp, rfl⟩
        · rw [h] at hk
          simp at hk

/-! ## The sides and the map of a rotated form -/

/-- **The variables of a side of a rotated form**: those of the given expression with its keys, or the readers of a
transport of a bank current past the ports or their duals, keyed by `transFKeys`. -/
theorem side_leaves_cases (i : ℕ) (s : Bool) (D : List (ℕ × Bool)) (ok : Bool) (wires tgtWires : List Item)
    (x : CExpr P.R.signature) (xk : List PlusVarKey) :
    (plusVarLeaves (Cat.sideE ws D ok wires tgtWires x) = plusVarLeaves x ∧
        sideKeys Cat ws i s D ok wires tgtWires xk = xk) ∨
      (∃ (D' : List (ℕ × Bool)) (M : ℕ), Cat.bank M ∧
        plusVarLeaves (Cat.sideE ws D ok wires tgtWires x) = transReads Cat ws M D' ∧
        sideKeys Cat ws i s D ok wires tgtWires xk = transFKeys i s 0 D'.length) ∨
      (plusVarLeaves (Cat.sideE ws D ok wires tgtWires x) = [] ∧ sideKeys Cat ws i s D ok wires tgtWires xk = []) := by
  by_cases hok : ok = true
  swap
  · left
    simp only [PlusCatalogue.sideE, sideKeys, hok, Bool.false_eq_true, ↓reduceIte]
    constructor <;> (first | rfl | trivial | simp)
  subst hok
  rcases wires with _ | ⟨(⟨i1, d1⟩ | a), _ | ⟨w2, rest⟩⟩ <;>
    rcases tgtWires with _ | ⟨(⟨i2, d2⟩ | b), _ | ⟨t2, rest'⟩⟩
  · right; right
    simp only [PlusCatalogue.sideE, PlusCatalogue.sideCore, sideKeys, ↓reduceIte, leaves_idPorts]
    exact ⟨trivial, trivial⟩
  all_goals try (left; constructor <;> (first | rfl | trivial | simp))
  all_goals (
  simp only [PlusCatalogue.sideE, sideKeys, ↓reduceIte, PlusCatalogue.sideCore]
  generalize hl : Cat.wl a = l
  rcases l with _ | ⟨⟨N, o⟩, _ | ⟨c, l'⟩⟩
  · left; constructor <;> (first | rfl | trivial | simp)
  · cases o with
    | true =>
      simp only []
      by_cases hc : (Cat.inclusion (Cat.side a) a).isSome = true ∧
          Cat.bank (Cat.trW (WordNode.dualWord (Cat.portsWord ws D)) N) ∧
          Cat.trF ws D (Cat.trW (WordNode.dualWord (Cat.portsWord ws D)) N) = N ∧
          Cat.wl b = [(Cat.trW (WordNode.dualWord (Cat.portsWord ws D)) N, true)]
      · right; left
        refine ⟨D, Cat.trW (WordNode.dualWord (Cat.portsWord ws D)) N, hc.2.1, ?_, by simp only [hc, and_self,
          ↓reduceIte]⟩
        simp only [hc, and_self, ↓reduceIte, plusVarLeaves, leaves_idPorts, leaves_transF, List.nil_append,
          List.append_nil]
      · left
        simp only [hc, ↓reduceIte]
        constructor <;> (first | rfl | trivial | simp)
    | false =>
      simp only []
      by_cases hc : Cat.bank N ∧ Cat.wl b = [(Cat.trF ws (dualPorts D) N, false)]
      · right; left
        refine ⟨dualPorts D, N, hc.1, ?_, by simp only [hc, and_self, ↓reduceIte]⟩
        simp only [hc, and_self, ↓reduceIte, plusVarLeaves, leaves_idPorts, leaves_cupPorts, leaves_capPorts,
          leaves_transF, List.nil_append, List.append_nil]
      · left
        simp only [hc, ↓reduceIte]
        constructor <;> (first | rfl | trivial | simp)
  · left; constructor <;> (first | rfl | trivial | simp))

/-! ## The map of a rotated form in the expansion is keyed -/

section Keyed

variable (K : RecordKit) (r : Record) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)

/-- Leaves keyed by a list of keys, at the legs `leg`. -/
def KeyedLg (l : List (CExpr P.R.signature)) (ks : List PlusVarKey) : Prop :=
  l.length = ks.length ∧ ∀ (m : ℕ) (key : PlusVarKey) (x : CExpr P.R.signature), ks[m]? = some key → l[m]? = some x →
    KeyLeaf Cat K r leg key x

theorem keyedLg_append {l₁ l₂ : List (CExpr P.R.signature)} {k₁ k₂ : List PlusVarKey}
    (h₁ : KeyedLg Cat K r leg l₁ k₁) (h₂ : KeyedLg Cat K r leg l₂ k₂) :
    KeyedLg Cat K r leg (l₁ ++ l₂) (k₁ ++ k₂) := by
  refine ⟨by simp [h₁.1, h₂.1], fun m key x hk hx => ?_⟩
  by_cases hm : m < l₁.length
  · rw [List.getElem?_append_left hm] at hx
    rw [List.getElem?_append_left (by rw [← h₁.1]; exact hm)] at hk
    exact h₁.2 m key x hk hx
  · rw [List.getElem?_append_right (by omega)] at hx
    rw [List.getElem?_append_right (by rw [← h₁.1]; omega), ← h₁.1] at hk
    exact h₂.2 _ key x hk hx

theorem length_transReads (M : ℕ) : ∀ D : List (ℕ × Bool), (transReads Cat ws M D).length = D.length
  | [] => rfl
  | _ :: L => by simp [transReads, length_transReads M L]

theorem length_transFKeys (i : ℕ) (s : Bool) : ∀ (n off : ℕ), (transFKeys i s off n).length = n
  | 0, _ => rfl
  | n + 1, off => by simp [transFKeys, length_transFKeys i s n (off + 1)]

theorem trF_bank (hbank : ∀ (Y : Word) (M : ℕ), Cat.bank M → Cat.bank (Cat.trW Y M)) {M : ℕ} (hM : Cat.bank M) :
    ∀ D : List (ℕ × Bool), Cat.bank (Cat.trF ws D M)
  | [] => hM
  | _ :: L => hbank _ _ (trF_bank hbank hM L)

/-- **The readers of a transport of a bank current are keyed by `transFKeys`**, when every bank current read forwards
is a letter of a wire. -/
theorem transReads_keyed (hbank : ∀ (Y : Word) (M : ℕ), Cat.bank M → Cat.bank (Cat.trW Y M))
    (hwl : ∀ c : ℕ, Cat.bank c → ∃ a', (c, false) ∈ Cat.wl a') (i : ℕ) (s : Bool) {M : ℕ} (hM : Cat.bank M)
    (D : List (ℕ × Bool)) :
    KeyedLg Cat K r leg (transReads Cat ws M D) (transFKeys i s 0 D.length) := by
  refine ⟨by rw [length_transReads, length_transFKeys], fun t key x hk hx => ?_⟩
  obtain ⟨m, -, rfl, rfl⟩ := transFKeys_transReads Cat ws i s M D 0 t key x hk hx
  exact ⟨_, rfl, hwl _ (trF_bank Cat ws hbank hM _)⟩

/-- **A side of a rotated form is keyed by `sideKeys`**, when the given expression is keyed by its keys. -/
theorem side_keyed (hbank : ∀ (Y : Word) (M : ℕ), Cat.bank M → Cat.bank (Cat.trW Y M))
    (hwl : ∀ c : ℕ, Cat.bank c → ∃ a', (c, false) ∈ Cat.wl a') (i : ℕ) (s : Bool) (D : List (ℕ × Bool)) (ok : Bool)
    (wires tgtWires : List Item) (x : CExpr P.R.signature) (xk : List PlusVarKey)
    (hx : KeyedLg Cat K r leg (plusVarLeaves x) xk) :
    KeyedLg Cat K r leg (plusVarLeaves (Cat.sideE ws D ok wires tgtWires x)) (sideKeys Cat ws i s D ok wires tgtWires xk) := by
  rcases side_leaves_cases Cat ws i s D ok wires tgtWires x xk with ⟨h1, h2⟩ | ⟨D', M, hM, h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]; exact hx
  · rw [h1, h2]; exact transReads_keyed Cat ws K r leg hbank hwl i s hM D'
  · rw [h1, h2]; exact ⟨rfl, fun _ _ _ hk => by simp at hk⟩

/-- **The map of a rotated form in the expansion is keyed by `rotTextKeys`** (`RotTextLeavesOK`), when the transports
keep bank currents in the bank and every bank current read forwards is a letter of a wire. -/
theorem rotTextKeys_ok (hbank : ∀ (Y : Word) (M : ℕ), Cat.bank M → Cat.bank (Cat.trW Y M))
    (hwl : ∀ c : ℕ, Cat.bank c → ∃ a', (c, false) ∈ Cat.wl a') :
    RotTextLeavesOK Cat K r leg (rotTextKeys Cat r.program (r.exprLegs K)) := by
  intro env envK henv i tR tL j k x _ hx
  simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hx
  obtain ⟨xR, hxR, xL, hxL, xJ, hxJ, lR, hlR, lL, hlL, lJ, hlJ, cJ, hcJ, cR, hcR, cL, hcL, cLt, hcLt, cRt, hcRt,
    rfl⟩ := hx
  unfold rotTextKeys
  rw [hlR, hlL, hlJ]
  simp only [hcJ, hcR, hcL, hcLt, hcRt]
  have kR := side_keyed Cat r.program K r leg hbank hwl i true (dualPorts (Cat.ports r.program cJ.1))
    (cJ.1.all (itemIsNode r.program)) cR.1 cRt.2 xR (envK tR) (henv tR xR hxR)
  have kL := side_keyed Cat r.program K r leg hbank hwl i false (dualPorts (Cat.ports r.program cJ.1))
    (cJ.1.all (itemIsNode r.program)) cL.1 cLt.2 xL (envK tL) (henv tL xL hxL)
  have kJ : KeyedLg Cat K r leg (plusVarLeaves xJ) (envK j) := henv j xJ hxJ
  show KeyedLg Cat K r leg _ _
  simp only [plusVarLeaves, leaves_idPorts, leaves_cupPorts, leaves_capPorts, List.nil_append, List.append_nil]
  exact keyedLg_append Cat K r leg (keyedLg_append Cat K r leg kL kR) kJ

end Keyed

end SymPlGH.Paper.Section14Record
