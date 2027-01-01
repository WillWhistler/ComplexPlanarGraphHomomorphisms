module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenIdPass

/-!
# The other line keys of the memo table, node by node

See Lemma 14.37. Besides the identities, the keys of the memo table read by the even evaluator on lines
are the read cups, the read caps, and the transports by the transport coupons (`rail = false`) of the last letter of a
port and of a current through a port (`IsLine`). The step at such a key reads only such keys of smaller rank and the
identities of the nodes (`memoStep_congr_line`). So, after the identities, one pass over the nodes adds at every node
a table of these keys (`restTabsUpTo`), and the tables read at the line keys are the keyed handles
(`restTabsUpTo_spec`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CompressedExpansion WordProgram Forced OExpr Letter Word dualLetter DecoProgram
  DecoNode eraseDecorated trW)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

/-! ## The line keys -/

/-- **A key read on lines**: every key except the transports by the rail coupons of the strips. -/
def IsLine {B : ℕ} : MemoKey R B → Prop
  | .trT true _ _ _ _ _ => False
  | .trH true _ _ _ _ _ _ _ => False
  | _ => True

section Congr

variable (X : CompressedExpansion R.signature) (cl : ℕ → Fin R.letters) (tr : Letter → ℕ → ℕ)
  (tp : Letter → ℕ → Fin R.signature.coupons)
  (tin : ∀ x M, R.signature.input (tp x M) = [X.letterOf x, cl M])
  (tout : ∀ x M, R.signature.output (tp x M) = [cl (tr x M), X.letterOf x])
  (P : DecoProgram) (D : DecoReading R)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (letterCap : ∀ a : Letter, OExpr R.signature [X.letterOf (dualLetter a), X.letterOf a] [])
  (hF : ∀ a, Forced R laws (letterCap a)) (T : EvenTables M hsize Λ val)
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool)
  (leaf : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), Expr.Labels R.Perms R.readerCount e →
    R.Perms → SelWord R → Fin M.blocks → T.Entry)
  (letterH : Letter → R.Perms → (decoAlg P D).Sel → Fin M.blocks → T.Entry)
  (rr : Fin R.letters) (kc : Letter → Fin R.signature.coupons)
  (tinS : ∀ x M, R.signature.input ((fun z _ => kc z : Letter → ℕ → Fin R.signature.coupons) x M) = [X.letterOf x, rr])
  (toutS : ∀ x M, R.signature.output ((fun z _ => kc z : Letter → ℕ → Fin R.signature.coupons) x M) = [rr, X.letterOf x])

set_option linter.unusedSimpArgs false in
/-- **The step at a line key reads the table only at line keys of the table of smaller rank** (Lemma 14.37). -/
theorem memoStep_congr_line (n : ℕ) (G : Finset ℕ) (hG : ∀ x N, N ∈ G → tr x N ∈ G)
    (hlast : ∀ x, x < n → ∀ b, lastCur (pw (eraseDecorated P) x b) ∈ G)
    (k : MemoKey R M.blocks) (hk : k.Good n G) (hl : IsLine k) (f f' : MemoKey R M.blocks → T.Entry)
    (hag : ∀ k' : MemoKey R M.blocks, k'.Good n G → IsLine k' → k'.rank n < k.rank n → f k' = f' k') :
    memoStep laws X cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf letterH rr kc tinS toutS n k f =
      memoStep laws X cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf letterH rr kc tinS toutS n k
        f' := by
  cases k with
  | idRef j g b h col =>
      have hj : j < n := hk
      have hrec : ∀ x, x < j → ∀ g' b' h' c', f (.idRef x g' b' h' c') = f' (.idRef x g' b' h' c') :=
        fun x hx g' b' h' c' => hag _ (show x < n by omega) trivial (show x < j from hx)
      unfold memoStep
      cases P.node j <;> dsimp only <;> (try split_ifs) <;> (try simp (disch := assumption) only [hrec])
  | cup j b g h col =>
      have hj : j < n := hk
      have hrec : ∀ x, x < j → ∀ b' g' h' c', f (.cup x b' g' h' c') = f' (.cup x b' g' h' c') :=
        fun x hx b' g' h' c' => hag _ (show x < n by omega) trivial (show n + x < n + j by omega)
      have hid : ∀ x g' b' h' c', x < n → f (.idRef x g' b' h' c') = f' (.idRef x g' b' h' c') :=
        fun x g' b' h' c' hx => hag _ hx trivial (show x < n + j by omega)
      unfold memoStep
      rw [idSelF_congr P D T leaf hid]
      cases P.node j <;> dsimp only <;> (try split_ifs) <;> (try simp (disch := assumption) only [hrec])
  | cap j b g h col =>
      have hj : j < n := hk
      have hrec : ∀ x, x < j → ∀ b' g' h' c', f (.cap x b' g' h' c') = f' (.cap x b' g' h' c') :=
        fun x hx b' g' h' c' => hag _ (show x < n by omega) trivial (show n + x < n + j by omega)
      have hid : ∀ x g' b' h' c', x < n → f (.idRef x g' b' h' c') = f' (.idRef x g' b' h' c') :=
        fun x g' b' h' c' hx => hag _ hx trivial (show x < n + j by omega)
      unfold memoStep
      rw [idSelF_congr P D T leaf hid]
      cases P.node j <;> dsimp only <;> (try split_ifs) <;> (try simp (disch := assumption) only [hrec])
  | trT rail i b g h col =>
      cases rail with
      | true => exact absurd hl id
      | false =>
          have hi : i < n := hk
          have hrecT : ∀ x, x < i → ∀ b' g' h' c', f (.trT false x b' g' h' c') = f' (.trT false x b' g' h' c') :=
            fun x hx b' g' h' c' => hag _ (show x < n by omega) trivial (show n + x < n + i by omega)
          have hrecH : ∀ x, x < i → ∀ b' N', N' ∈ G → ∀ g' cs' h' c',
              f (.trH false x b' N' g' cs' h' c') = f' (.trH false x b' N' g' cs' h' c') :=
            fun x hx b' N' hN g' cs' h' c' => hag _ ⟨show x < n by omega, hN⟩ trivial (show n + x < n + i by omega)
          have hid : ∀ x g' b' h' c', x < n → f (.idRef x g' b' h' c') = f' (.idRef x g' b' h' c') :=
            fun x g' b' h' c' hx => hag _ hx trivial (show x < n + i by omega)
          exact trTStepL_congr X cl tr tp tin tout P D T couponOut carries leaf n G hG false i b g h col
            (fun x hx b => hlast x (by omega) b) hrecT hrecH hid
  | trH rail i b N g cs h col =>
      cases rail with
      | true => exact absurd hl id
      | false =>
          obtain ⟨hi, hN⟩ := hk
          have hrecH : ∀ x, x < i → ∀ b' N', N' ∈ G → ∀ g' cs' h' c',
              f (.trH false x b' N' g' cs' h' c') = f' (.trH false x b' N' g' cs' h' c') :=
            fun x hx b' N' hN g' cs' h' c' => hag _ ⟨show x < n by omega, hN⟩ trivial (show n + x < n + i by omega)
          have hid : ∀ x g' b' h' c', x < n → f (.idRef x g' b' h' c') = f' (.idRef x g' b' h' c') :=
            fun x g' b' h' c' hx => hag _ hx trivial (show x < n + i by omega)
          exact trHStepL_congr X cl tr tp tin tout P D T couponOut carries leaf n G hG false i b N g cs h col hN
            hrecH hid

end Congr

/-! ## The tables of the other line keys -/

/-- **The other line keys of a node**: the read cup, the read cap and the transport of the last letter (with the
orientation, the accumulated member and the twist), and the transport of a current (with the orientation, the
current among `q` listed ones, the accumulated member, the selected letter of the current and the twist). -/
abbrev RestKey (R : RecordDatum L) (q : ℕ) :=
  (Fin 3 × (Bool × R.Perms × R.Perms)) ⊕ (Bool × Fin q × R.Perms × Slot R × R.Perms)

/-- The number of the other line keys of a node. -/
abbrev restKeyCard (R : RecordDatum L) (q : ℕ) : ℕ := Fintype.card (RestKey R q)

/-- The other line keys of a node, enumerated. -/
def restKeyEquiv (q : ℕ) : RestKey R q ≃ Fin (restKeyCard R q) := Fintype.equivFin _

section Tables

variable (T : EvenTables M hsize Λ val) (Gl : List ℕ)

/-- The tables of the other line keys of the nodes. -/
abbrev RestTab := Tab T (restKeyCard R Gl.length)

/-- **The memo key** of one of the other line keys of the node `j` at a block. -/
def keyOf (j : ℕ) : RestKey R Gl.length → Fin M.blocks → MemoKey R M.blocks
  | .inl (t, (b, g, h)), col =>
      if t.val = 0 then .cup j b g h col else if t.val = 1 then .cap j b g h col else .trT false j b g h col
  | .inr (b, Ni, g, cs, h), col => .trH false j b (Gl.get Ni) g cs h col

/-- The table of a node read at a key, empty off the tables. -/
def restAt (rtabs : List (RestTab T Gl)) (j : ℕ) (key : RestKey R Gl.length) (col : Fin M.blocks) : T.Entry :=
  (rtabs.getD j fun _ => noneCol T) (restKeyEquiv Gl.length key) col

/-- **The tables read at the line keys**: the identities in the tables of the identities, the other line keys in the
tables of the other keys (a transport of a current only at the listed currents). -/
def lineLook (idTabs : List (IdTab T)) (rtabs : List (RestTab T Gl)) : MemoKey R M.blocks → T.Entry
  | .idRef j g b h col => lookCol T idTabs j g b h col
  | .cup j b g h col => restAt T Gl rtabs j (.inl (0, (b, g, h))) col
  | .cap j b g h col => restAt T Gl rtabs j (.inl (1, (b, g, h))) col
  | .trT false i b g h col => restAt T Gl rtabs i (.inl (2, (b, g, h))) col
  | .trH false i b N g cs h col =>
      if hN : Gl.idxOf N < Gl.length then restAt T Gl rtabs i (.inr (b, ⟨Gl.idxOf N, hN⟩, g, cs, h)) col else none
  | _ => none

/-- Appending a table does not change the lookup at an earlier node. -/
theorem restAt_append (rtabs : List (RestTab T Gl)) (x : RestTab T Gl) {i : ℕ} (hi : i < rtabs.length) :
    restAt T Gl (rtabs ++ [x]) i = restAt T Gl rtabs i := by
  funext key col
  simp only [restAt, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

/-- The lookup at the last appended table is that table at the index of the key. -/
theorem restAt_last (rtabs : List (RestTab T Gl)) (x : RestTab T Gl) (key : RestKey R Gl.length)
    (col : Fin M.blocks) : restAt T Gl (rtabs ++ [x]) rtabs.length key col = x (restKeyEquiv Gl.length key) col := by
  simp [restAt, List.getD_eq_getElem?_getD]

end Tables

section Pass

variable (X : CompressedExpansion R.signature) (cl : ℕ → Fin R.letters) (tr : Letter → ℕ → ℕ)
  (tp : Letter → ℕ → Fin R.signature.coupons)
  (tin : ∀ x M, R.signature.input (tp x M) = [X.letterOf x, cl M])
  (tout : ∀ x M, R.signature.output (tp x M) = [cl (tr x M), X.letterOf x])
  (P : DecoProgram) (D : DecoReading R)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (letterCap : ∀ a : Letter, OExpr R.signature [X.letterOf (dualLetter a), X.letterOf a] [])
  (hF : ∀ a, Forced R laws (letterCap a)) (T : EvenTables M hsize Λ val)
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool)
  (leaf : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), Expr.Labels R.Perms R.readerCount e →
    R.Perms → SelWord R → Fin M.blocks → T.Entry)
  (letterH : Letter → R.Perms → (decoAlg P D).Sel → Fin M.blocks → T.Entry)
  (rr : Fin R.letters) (kc : Letter → Fin R.signature.coupons)
  (tinS : ∀ x M, R.signature.input ((fun z _ => kc z : Letter → ℕ → Fin R.signature.coupons) x M) = [X.letterOf x, rr])
  (toutS : ∀ x M, R.signature.output ((fun z _ => kc z : Letter → ℕ → Fin R.signature.coupons) x M) = [rr, X.letterOf x])
  (Gl : List ℕ) (idTabs : List (IdTab T))

/-- The table of the other line keys of the node `j` from the tables before it: the step at every key. -/
def restTabOf (rtabs : List (RestTab T Gl)) (j : ℕ) : RestTab T Gl := fun k col =>
  memoStep laws X cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf letterH rr kc tinS toutS P.length
    (keyOf Gl j ((restKeyEquiv Gl.length).symm k) col) (lineLook T Gl idTabs rtabs)

/-- **The tables of the other line keys of the first `m` nodes.** -/
def restTabsUpTo : ℕ → List (RestTab T Gl)
  | 0 => []
  | m + 1 => restTabsUpTo m ++
      [restTabOf X cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf letterH rr kc tinS toutS Gl
        idTabs (restTabsUpTo m) m]

/-- There are `m` tables of the other line keys up to the node `m`. -/
theorem length_restTabsUpTo : ∀ m, (restTabsUpTo X cl tr tp tin tout P D letterCup letterCap hF T couponOut carries
    leaf letterH rr kc tinS toutS Gl idTabs m).length = m
  | 0 => rfl
  | m + 1 => by simp [restTabsUpTo, length_restTabsUpTo m]

/-- The tables up to `m + 1` agree with the tables up to `m` at every earlier node. -/
theorem restTabsUpTo_succ_at (m i : ℕ) (hi : i < m) :
    restAt T Gl (restTabsUpTo X cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf letterH rr kc
      tinS toutS Gl idTabs (m + 1)) i =
    restAt T Gl (restTabsUpTo X cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf letterH rr kc
      tinS toutS Gl idTabs m) i := by
  simp only [restTabsUpTo]
  exact restAt_append T Gl _ _ (by rw [length_restTabsUpTo]; exact hi)

/-- The table of the node `m` in the tables up to `m + 1` is the table of the node `m`. -/
theorem restTabsUpTo_succ_last (m : ℕ) (key : RestKey R Gl.length) (col : Fin M.blocks) :
    restAt T Gl (restTabsUpTo X cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf letterH rr kc
      tinS toutS Gl idTabs (m + 1)) m key col =
    restTabOf X cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf letterH rr kc tinS toutS Gl idTabs
      (restTabsUpTo X cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf letterH rr kc tinS toutS Gl
        idTabs m) m (restKeyEquiv Gl.length key) col := by
  simp only [restTabsUpTo]
  have := restAt_last T Gl (restTabsUpTo X cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf letterH
    rr kc tinS toutS Gl idTabs m) (restTabOf X cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf
    letterH rr kc tinS toutS Gl idTabs (restTabsUpTo X cl tr tp tin tout P D letterCup letterCap hF T couponOut carries
    leaf letterH rr kc tinS toutS Gl idTabs m) m) key col
  rwa [length_restTabsUpTo] at this

/-- The value of a line key. -/
abbrev evalK := evalKey laws X cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf letterH rr kc tinS
  toutS

/-- The node of a line key read in the tables of the other keys. -/
def restNode {B : ℕ} : MemoKey R B → Option ℕ
  | .idRef _ _ _ _ _ => none
  | k => some k.node

/-- **The tables of the other line keys are the keyed handles** (Lemma 14.37): after the pass over the first `m` nodes,
the tables read at every line key of the program whose current is listed and whose node, for the other keys, comes
before `m` give its value. -/
theorem restTabsUpTo_spec (hid : ∀ i, i < P.length → ∀ g b h, lookCol T idTabs i g b h =
      fun col => idRefD P D T leaf i g b h col)
    (hG : ∀ x N, N ∈ Gl.toFinset → tr x N ∈ Gl.toFinset)
    (hlast : ∀ x, x < P.length → ∀ b, lastCur (pw (eraseDecorated P) x b) ∈ Gl.toFinset) :
    ∀ m : ℕ, ∀ k : MemoKey R M.blocks, k.Good P.length Gl.toFinset → IsLine k → (∀ i, restNode k = some i → i < m) →
      lineLook T Gl idTabs (restTabsUpTo X cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf letterH
        rr kc tinS toutS Gl idTabs m) k =
      evalK X cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf letterH rr kc tinS toutS k := by
  intro m
  induction m with
  | zero =>
      intro k hk hl hn
      cases k with
      | idRef j g b h col =>
          exact congrFun (hid j hk g b h) col
      | cup j b g h col => exact absurd (hn j rfl) (Nat.not_lt_zero j)
      | cap j b g h col => exact absurd (hn j rfl) (Nat.not_lt_zero j)
      | trT rail i b g h col => exact absurd (hn i rfl) (Nat.not_lt_zero i)
      | trH rail i b N g cs h col => exact absurd (hn i rfl) (Nat.not_lt_zero i)
  | succ m ih =>
      intro k hk hl hn
      -- the keys at the nodes before `m`, read in the tables before
      have hold : ∀ k' : MemoKey R M.blocks, k'.Good P.length Gl.toFinset → IsLine k' →
          (∀ i, restNode k' = some i → i < m) →
          lineLook T Gl idTabs (restTabsUpTo X cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf
            letterH rr kc tinS toutS Gl idTabs (m + 1)) k' =
            evalK X cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf letterH rr kc tinS toutS k' := by
        intro k' hk' hl' hn'
        rw [← ih k' hk' hl' hn']
        cases k' with
        | idRef j g b h col => rfl
        | cup j b g h col =>
            simp only [lineLook]
            rw [restTabsUpTo_succ_at X cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf letterH rr kc
              tinS toutS Gl idTabs m j (hn' j rfl)]
        | cap j b g h col =>
            simp only [lineLook]
            rw [restTabsUpTo_succ_at X cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf letterH rr kc
              tinS toutS Gl idTabs m j (hn' j rfl)]
        | trT rail i b g h col =>
            cases rail
            · simp only [lineLook]
              rw [restTabsUpTo_succ_at X cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf letterH rr
                kc tinS toutS Gl idTabs m i (hn' i rfl)]
            · rfl
        | trH rail i b N g cs h col =>
            cases rail
            · simp only [lineLook]
              rw [restTabsUpTo_succ_at X cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf letterH rr
                kc tinS toutS Gl idTabs m i (hn' i rfl)]
            · rfl
      -- the step at the new node
      have hnew : ∀ (key : RestKey R Gl.length) (col : Fin M.blocks), (keyOf Gl m key col).Good P.length Gl.toFinset →
          restAt T Gl (restTabsUpTo X cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf letterH rr kc
            tinS toutS Gl idTabs (m + 1)) m key col =
          evalK X cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf letterH rr kc tinS toutS
            (keyOf Gl m key col) := by
        intro key col hgood
        rw [restTabsUpTo_succ_last]
        have hline : IsLine (keyOf Gl m key col) := by
          rcases key with ⟨t, b, g, h⟩ | ⟨b, Ni, g, cs, h⟩
          · simp only [keyOf]; split_ifs <;> trivial
          · trivial
        have hrank : (keyOf Gl m key col).rank P.length = P.length + m := by
          rcases key with ⟨t, b, g, h⟩ | ⟨b, Ni, g, cs, h⟩
          · simp only [keyOf]; split_ifs <;> rfl
          · rfl
        simp only [restTabOf, Equiv.symm_apply_apply]
        rw [memoStep_congr_line X cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf letterH rr kc
          tinS toutS P.length Gl.toFinset hG hlast _ hgood hline _
          (evalK X cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf letterH rr kc tinS toutS)
          (fun k' hk' hl' hr => ih k' hk' hl' fun i hi => ?_)]
        · exact memoStep_evalKey X cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf letterH rr kc
            tinS toutS P.length _
        · rw [hrank] at hr
          cases k' with
          | idRef j g b h col => simp [restNode] at hi
          | cup j b g h col =>
              simp only [restNode, Option.some.injEq] at hi
              subst hi
              simp only [MemoKey.rank, MemoKey.node] at hr ⊢
              omega
          | cap j b g h col =>
              simp only [restNode, Option.some.injEq] at hi
              subst hi
              simp only [MemoKey.rank, MemoKey.node] at hr ⊢
              omega
          | trT rail i' b g h col =>
              simp only [restNode, Option.some.injEq] at hi
              subst hi
              simp only [MemoKey.rank, MemoKey.node] at hr ⊢
              omega
          | trH rail i' b N g cs h col =>
              simp only [restNode, Option.some.injEq] at hi
              subst hi
              simp only [MemoKey.rank, MemoKey.node] at hr ⊢
              omega
      cases k with
      | idRef j g b h col => exact hold _ hk hl (by simp [restNode])
      | cup j b g h col =>
          rcases Nat.lt_succ_iff_lt_or_eq.mp (hn j rfl) with hj | rfl
          · exact hold _ hk hl (by intro i hi; simp only [restNode, Option.some.injEq] at hi; subst hi; exact hj)
          · exact hnew (.inl (0, (b, g, h))) col hk
      | cap j b g h col =>
          rcases Nat.lt_succ_iff_lt_or_eq.mp (hn j rfl) with hj | rfl
          · exact hold _ hk hl (by intro i hi; simp only [restNode, Option.some.injEq] at hi; subst hi; exact hj)
          · exact hnew (.inl (1, (b, g, h))) col hk
      | trT rail i b g h col =>
          cases rail with
          | true => exact absurd hl id
          | false =>
              rcases Nat.lt_succ_iff_lt_or_eq.mp (hn i rfl) with hi | rfl
              · exact hold _ hk hl (by intro i' hi'; simp only [restNode, Option.some.injEq] at hi'; subst hi'; exact hi)
              · exact hnew (.inl (2, (b, g, h))) col hk
      | trH rail i b N g cs h col =>
          cases rail with
          | true => exact absurd hl id
          | false =>
              rcases Nat.lt_succ_iff_lt_or_eq.mp (hn i rfl) with hi | rfl
              · exact hold _ hk hl (by intro i' hi'; simp only [restNode, Option.some.injEq] at hi'; subst hi'; exact hi)
              · have hN : N ∈ Gl := List.mem_toFinset.mp hk.2
                have hidx : Gl.idxOf N < Gl.length := List.idxOf_lt_length_of_mem hN
                have hkey : keyOf Gl i (.inr (b, ⟨Gl.idxOf N, hidx⟩, g, cs, h)) col = .trH false i b N g cs h col := by
                  simp only [keyOf, List.get_eq_getElem, List.getElem_idxOf hidx]
                have := hnew (.inr (b, ⟨Gl.idxOf N, hidx⟩, g, cs, h)) col (by rw [hkey]; exact hk)
                rw [hkey] at this
                simp only [lineLook, hidx, ↓reduceDIte]
                exact this

end Pass

end SymPlGH.Evaluation.Odd.Record.EvenProg
