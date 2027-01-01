module

public import SymPlGH.Paper.Section14PlusDirProgram

/-!
# Finite tables as programs (proof of Lemma 14.36, the tables of the recursion along the program)

A function of finitely many coordinates, each below a fixed bound, is read off one fixed list of its values, listed in
lexicographic order of the coordinates (`keysL`), at the place computed from the coordinates (`idxAt`): the program
`finTableP` (`finTableP_run`). Its values are bounded by the bound of the function (`finTableP_le`). The products of the
bijections of the names, their action on the names and the steps of the letters are such tables.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Complexity.TM2ThreadedListFold
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run addP addP_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run natMulProgram natMulProgram_run)

set_option quotPrecheck false
set_option hygiene false

local notation "𝐍" => natBitEncoding
local notation "𝐋" => listBitEncoding natBitEncoding

/-! ## Keys of any number of coordinates -/

/-- **The keys below the bounds `ns`**, in lexicographic order. -/
def keysL : List ℕ → List (List ℕ)
  | [] => [[]]
  | n :: ns => (List.range n).flatMap fun i => (keysL ns).map (i :: ·)

theorem length_keysL : ∀ ns : List ℕ, (keysL ns).length = ns.prod
  | [] => rfl
  | n :: ns => by
      simp only [keysL, List.prod_cons]
      rw [length_flatMap_range_uniform _ ns.prod _ fun i => by rw [List.length_map, length_keysL ns]]

/-- **The place of the coordinates `xs` from the place `i` on**, for the bounds `ns`. -/
def idxAt : List ℕ → ℕ → List ℕ → ℕ
  | [], _, _ => 0
  | n :: ns, i, xs => xs.getD i 0 * ns.prod + idxAt ns (i + 1) xs

/-- Coordinates from the place `i` on below the bounds. -/
def KeyBelow : List ℕ → ℕ → List ℕ → Prop
  | [], _, _ => True
  | n :: ns, i, xs => xs.getD i 0 < n ∧ KeyBelow ns (i + 1) xs

theorem idxAt_lt : ∀ (ns : List ℕ) (i : ℕ) (xs : List ℕ), KeyBelow ns i xs → idxAt ns i xs < ns.prod
  | [], _, _, _ => by simp [idxAt]
  | n :: ns, i, xs, ⟨h, h'⟩ => by
      have ih := idxAt_lt ns (i + 1) xs h'
      simp only [idxAt, List.prod_cons]
      calc xs.getD i 0 * ns.prod + idxAt ns (i + 1) xs < xs.getD i 0 * ns.prod + ns.prod := by omega
        _ = (xs.getD i 0 + 1) * ns.prod := by ring
        _ ≤ n * ns.prod := Nat.mul_le_mul_right _ h

/-- **The key at the place of the coordinates is the coordinates**, the coordinates from the place `i` on being as many
as the bounds. -/
theorem getD_keysL_eq : ∀ (ns : List ℕ) (i : ℕ) (xs : List ℕ), KeyBelow ns i xs → xs.length = i + ns.length →
    (keysL ns).getD (idxAt ns i xs) [] = xs.drop i
  | [], i, xs, _, hl => by
      simp only [List.length_nil, Nat.add_zero] at hl
      simp [keysL, idxAt, List.drop_eq_nil_of_le (le_of_eq hl)]
  | n :: ns, i, xs, ⟨h, h'⟩, hl => by
      simp only [List.length_cons] at hl
      have ih := getD_keysL_eq ns (i + 1) xs h' (by omega)
      have hlt := idxAt_lt ns (i + 1) xs h'
      simp only [keysL, idxAt]
      rw [getD_flatMap_range_uniform _ _ ns.prod _ (fun j => by rw [List.length_map, length_keysL]) h hlt,
        List.getD_eq_getElem _ _ (by rw [List.length_map, length_keysL]; exact hlt), List.getElem_map,
        ← List.getD_eq_getElem _ [] (by rw [length_keysL]; exact hlt), ih]
      have hi : i < xs.length := by omega
      rw [List.drop_eq_getElem_cons hi, List.getD_eq_getElem _ _ hi]

/-! ## The program of a table -/

/-- The place of the coordinates of the input, from the place `i` on, as a program. -/
def idxAtP : List ℕ → ℕ → Program (List ℕ) ℕ 𝐋 𝐍
  | [], _ => natProgram 0
  | _ :: ns, i => addP (natMulProgram (getDP (natProgram i) (Program.identity 𝐋) 0) (natProgram ns.prod))
      (idxAtP ns (i + 1))

theorem idxAtP_run : ∀ (ns : List ℕ) (i : ℕ) (xs : List ℕ), (idxAtP ns i).run xs = idxAt ns i xs
  | [], _, _ => by simp [idxAtP, idxAt]
  | _ :: ns, i, xs => by
      simp only [idxAtP, idxAt, addP_run, natMulProgram_run, getDP_run, natProgram_run, Program.identity_run,
        idxAtP_run ns (i + 1) xs]

/-- **A finite table as a program**: the value of `f` at the coordinates of the input, read off the list of the values
of `f` at the keys below the bounds `ns`. -/
def finTableP (ns : List ℕ) (f : List ℕ → ℕ) : Program (List ℕ) ℕ 𝐋 𝐍 :=
  getDP (idxAtP ns 0) (constant 𝐋 𝐋 ((keysL ns).map f)) 0

/-- **The program of a table reads the value of `f`** at coordinates below the bounds, as many as the bounds. -/
theorem finTableP_run (ns : List ℕ) (f : List ℕ → ℕ) {xs : List ℕ} (hb : KeyBelow ns 0 xs)
    (hl : xs.length = ns.length) : (finTableP ns f).run xs = f xs := by
  have hlt := idxAt_lt ns 0 xs hb
  have hk := getD_keysL_eq ns 0 xs hb (by omega)
  simp only [finTableP, getDP_run, idxAtP_run, constant_run, List.drop_zero] at hk ⊢
  rw [List.getD_eq_getElem _ _ (by rw [List.length_map, length_keysL]; exact hlt), List.getElem_map,
    ← List.getD_eq_getElem _ [] (by rw [length_keysL]; exact hlt), hk]

/-- **The values of the program of a table are bounded** by a bound of `f`. -/
theorem finTableP_le (ns : List ℕ) (f : List ℕ → ℕ) {M : ℕ} (hM : ∀ k, f k ≤ M) (xs : List ℕ) :
    (finTableP ns f).run xs ≤ M := by
  simp only [finTableP, getDP_run, idxAtP_run, constant_run]
  rw [List.getD_eq_getElem?_getD]
  rcases h : ((keysL ns).map f)[idxAt ns 0 xs]? with _ | v
  · simp
  · obtain ⟨hlt, e⟩ := List.getElem?_eq_some_iff.mp h
    simp only [Option.getD_some]
    rw [← e, List.getElem_map]
    exact hM _

/-! ## The tables of the recursion along the program -/

section Recursion

variable {nG nN nS nD nF : ℕ} {G Nm S Δ : Type*} [Group G] [SMul G Nm] [Nonempty G] [Nonempty Nm] [Nonempty S]
  [Nonempty Δ] (encG : G → Fin nG) (encN : Nm → Fin nN) (encS : S → Fin nS) (encD : Δ → Fin nD)

/-- The products of the bijections, at their codes. -/
def dirMulF (k : List ℕ) : ℕ :=
  if h : k.getD 0 0 < nG ∧ k.getD 1 0 < nG then
    encG (Function.invFun encG ⟨_, h.1⟩ * Function.invFun encG ⟨_, h.2⟩) else 0

/-- The action of the bijections on the names, at their codes. -/
def dirActF (k : List ℕ) : ℕ :=
  if h : k.getD 0 0 < nG ∧ k.getD 1 0 < nN then encN (Function.invFun encG ⟨_, h.1⟩ • Function.invFun encN ⟨_, h.2⟩) else 0

/-- The steps of the letters by their factors `F`, at their codes. -/
def dirStepF (F : Fin nF → Nm → Bool → S → Δ → Δ) (k : List ℕ) : ℕ :=
  if h : k.getD 0 0 < nF ∧ k.getD 1 0 < nN ∧ k.getD 3 0 < nS ∧ k.getD 4 0 < nD then
    encD (F ⟨_, h.1⟩ (Function.invFun encN ⟨_, h.2.1⟩) (k.getD 2 0 = 1) (Function.invFun encS ⟨_, h.2.2.1⟩)
      (Function.invFun encD ⟨_, h.2.2.2⟩))
  else 0

/-- The states at the inside of the letters by their factors `F`, at their codes. -/
def dirNextF (F : Fin nF → Nm → Bool → S → S) (k : List ℕ) : ℕ :=
  if h : k.getD 0 0 < nF ∧ k.getD 1 0 < nN ∧ k.getD 3 0 < nS then
    encS (F ⟨_, h.1⟩ (Function.invFun encN ⟨_, h.2.1⟩) (k.getD 2 0 = 1) (Function.invFun encS ⟨_, h.2.2⟩))
  else 0

theorem toNat_lt_two_dir (b : Bool) : b.toNat < 2 := by cases b <;> decide

theorem toNat_eq_one_dir (b : Bool) : decide (b.toNat = 1) = b := by cases b <;> rfl

/-- **The table of the products computes the products at their codes.** -/
theorem finTableP_dirMulF (hG : Function.Injective encG) (a g : G) :
    (finTableP [nG, nG] (dirMulF encG)).run [(encG a : ℕ), (encG g : ℕ)] = encG (a * g) := by
  rw [finTableP_run [nG, nG] _ (xs := [(encG a : ℕ), (encG g : ℕ)]) (by simp only [KeyBelow, List.getD_cons_zero, List.getD_cons_succ]; exact ⟨(encG a).isLt, (encG g).isLt, trivial⟩) rfl]
  simp [dirMulF, Function.leftInverse_invFun hG _]

/-- **The table of the action computes the action at the codes.** -/
theorem finTableP_dirActF (hG : Function.Injective encG) (hN : Function.Injective encN) (a : G) (x : Nm) :
    (finTableP [nG, nN] (dirActF encG encN)).run [(encG a : ℕ), (encN x : ℕ)] = encN (a • x) := by
  rw [finTableP_run [nG, nN] _ (xs := [(encG a : ℕ), (encN x : ℕ)]) (by simp only [KeyBelow, List.getD_cons_zero, List.getD_cons_succ]; exact ⟨(encG a).isLt, (encN x).isLt, trivial⟩) rfl]
  simp [dirActF, Function.leftInverse_invFun hG _, Function.leftInverse_invFun hN _]

/-- **The table of the steps computes the steps of the letters at their codes**, the step of a leaf `Y` being that of
its factor `fac Y`. -/
theorem finTableP_dirStepF (hN : Function.Injective encN) (hS : Function.Injective encS)
    (hD : Function.Injective encD) (F : Fin nF → Nm → Bool → S → Δ → Δ) (fac : ℕ → ℕ) (hfac : ∀ Y, fac Y < nF)
    (step : ℕ × Nm × Bool → S → Δ → Δ) (hF : ∀ Y x b s d, step (Y, x, b) s d = F ⟨fac Y, hfac Y⟩ x b s d)
    (Y : ℕ) (x : Nm) (b : Bool) (s : S) (d : Δ) :
    (finTableP [nF, nN, 2, nS, nD] (dirStepF encN encS encD F)).run
        [fac Y, (encN x : ℕ), b.toNat, (encS s : ℕ), (encD d : ℕ)] = encD (step (Y, x, b) s d) := by
  rw [finTableP_run [nF, nN, 2, nS, nD] _ (xs := [fac Y, (encN x : ℕ), b.toNat, (encS s : ℕ), (encD d : ℕ)]) (by simp only [KeyBelow, List.getD_cons_zero, List.getD_cons_succ]; exact ⟨hfac Y, (encN x).isLt, toNat_lt_two_dir b, (encS s).isLt, (encD d).isLt, trivial⟩) rfl, hF]
  have hb : (b.toNat = 1) = (b = true) := by cases b <;> simp
  simp only [dirStepF, List.getD_cons_zero, List.getD_cons_succ, hfac Y, (encN x).isLt, (encS s).isLt,
    (encD d).isLt, and_self, ↓reduceDIte, Fin.eta, Function.leftInverse_invFun hN _, Function.leftInverse_invFun hS _,
    Function.leftInverse_invFun hD _]
  cases b <;> rfl

/-- **The table of the states computes the states at the inside of the letters at their codes.** -/
theorem finTableP_dirNextF (hN : Function.Injective encN) (hS : Function.Injective encS)
    (F : Fin nF → Nm → Bool → S → S) (fac : ℕ → ℕ) (hfac : ∀ Y, fac Y < nF)
    (next : ℕ × Nm × Bool → S → S) (hF : ∀ Y x b s, next (Y, x, b) s = F ⟨fac Y, hfac Y⟩ x b s)
    (Y : ℕ) (x : Nm) (b : Bool) (s : S) :
    (finTableP [nF, nN, 2, nS] (dirNextF encN encS F)).run [fac Y, (encN x : ℕ), b.toNat, (encS s : ℕ)] =
      encS (next (Y, x, b) s) := by
  rw [finTableP_run [nF, nN, 2, nS] _ (xs := [fac Y, (encN x : ℕ), b.toNat, (encS s : ℕ)]) (by simp only [KeyBelow, List.getD_cons_zero, List.getD_cons_succ]; exact ⟨hfac Y, (encN x).isLt, toNat_lt_two_dir b, (encS s).isLt, trivial⟩) rfl, hF]
  simp only [dirNextF, List.getD_cons_zero, List.getD_cons_succ, hfac Y, (encN x).isLt, (encS s).isLt, and_self,
    ↓reduceDIte, Fin.eta, Function.leftInverse_invFun hN _, Function.leftInverse_invFun hS _]
  cases b <;> rfl

theorem dirStepF_le (F : Fin nF → Nm → Bool → S → Δ → Δ) (k : List ℕ) : dirStepF encN encS encD F k ≤ nD := by
  unfold dirStepF; split_ifs <;> omega

theorem dirNextF_le (F : Fin nF → Nm → Bool → S → S) (k : List ℕ) : dirNextF encN encS F k ≤ nS := by
  unfold dirNextF; split_ifs <;> omega

end Recursion

/-! ## The entries of the nodes -/

section Entries

open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run lengthProgram lengthProgram_run)

variable {I A : Type} {eI : BitEncoding I} {eA : BitEncoding A}

/-- **The entries of the nodes as a program**: at every node below the length of the list `nodesP` of the nodes, the
entry read by `entP` at the node and the input. -/
def dirEntriesP (nodesP : Program I (List A) eI (listBitEncoding eA))
    (entP : Program (ℕ × I) (List ℕ) (prodBitEncoding 𝐍 eI) 𝐋) : Program I (List (List ℕ)) eI
      (listBitEncoding 𝐋) :=
  mapWithProgram ((framedPrefixRange eA).comp ((lengthProgram nodesP).fanout nodesP)) entP

/-- **The program of the entries lists the entries of the nodes below the length of the list of the nodes.** -/
theorem dirEntriesP_run (nodesP : Program I (List A) eI (listBitEncoding eA))
    (entP : Program (ℕ × I) (List ℕ) (prodBitEncoding 𝐍 eI) 𝐋) (x : I) :
    (dirEntriesP nodesP entP).run x = (List.range (nodesP.run x).length).map fun Y => entP.run (Y, x) := by
  simp [dirEntriesP, mapWithProgram_run, lengthProgram_run, framedPrefixRange_run]

end Entries

/-! ## The size of the tables -/

section Size

variable {nG nS nD : ℕ} {mulP actP stepP nextP : Program (List ℕ) ℕ 𝐋 𝐍}

theorem mem_keys4_lt {n₁ n₂ n₃ n₄ : ℕ} {k : List ℕ} (h : k ∈ keys4 n₁ n₂ n₃ n₄) : k.getD 3 0 < n₄ := by
  simp only [keys4, List.mem_flatMap, List.mem_range, List.mem_map] at h
  obtain ⟨b, -, a, -, s, -, d, hd, rfl⟩ := h
  simpa using hd

theorem mem_keys3_lt {n₁ n₂ n₃ : ℕ} {k : List ℕ} (h : k ∈ keys3 n₁ n₂ n₃) : k.getD 2 0 < n₃ := by
  simp only [keys3, List.mem_flatMap, List.mem_range, List.mem_map] at h
  obtain ⟨b, -, a, -, s, hs, rfl⟩ := h
  simpa using hs

/-- Every number of the tables is at most `V`. -/
def DirTablesBelow (V : ℕ) (st : List (List ℕ)) : Prop := ∀ t ∈ st, ∀ v ∈ t, v ≤ V

theorem lookRun_le {V : ℕ} {st : List (List ℕ)} (h : DirTablesBelow V st) (Y b a s d : ℕ) :
    lookRun nG nS nD st Y b a s d ≤ V := by
  unfold lookRun
  rw [List.getD_eq_getElem?_getD]
  rcases h' : (st.getD Y [])[runIdx nG nS nD b a s d]? with _ | v
  · simp
  · simp only [Option.getD_some]
    have hv := List.mem_of_getElem? h'
    rw [List.getD_eq_getElem?_getD] at hv
    rcases hY : st[Y]? with _ | t
    · rw [hY] at hv; simp at hv
    · rw [hY] at hv
      exact h t (List.mem_of_getElem? hY) v hv

theorem lookNext_le {V : ℕ} {st : List (List ℕ)} (h : DirTablesBelow V st) (Y b a s : ℕ) :
    lookNext nG nS nD st Y b a s ≤ V := by
  unfold lookNext
  rw [List.getD_eq_getElem?_getD]
  rcases h' : (st.getD Y [])[nextIdx nG nS nD b a s]? with _ | v
  · simp
  · simp only [Option.getD_some]
    have hv := List.mem_of_getElem? h'
    rw [List.getD_eq_getElem?_getD] at hv
    rcases hY : st[Y]? with _ | t
    · rw [hY] at hv; simp at hv
    · rw [hY] at hv
      exact h t (List.mem_of_getElem? hY) v hv

variable {mulT actT stepT nextT : List ℕ → ℕ}

/-- **One step keeps the numbers of the tables below `V`**, when the steps and the states of the letters are, and the
numbers of the directions and of the states are at most `V`. -/
theorem dirTablesBelow_step {V : ℕ} (hstep : ∀ k, stepT k ≤ V) (hnext : ∀ k, nextT k ≤ V) (hD : nD ≤ V) (hS : nS ≤ V)
    {st : List (List ℕ)} (h : DirTablesBelow V st) (e : List ℕ) :
    DirTablesBelow V (dirTableStep nG nS nD mulT actT stepT nextT (st, e)) := by
  intro t ht v hv
  simp only [dirTableStep, List.mem_append, List.mem_singleton] at ht
  rcases ht with ht | rfl
  · exact h t ht v hv
  · simp only [nodeTable, List.mem_append, List.mem_map] at hv
    rcases hv with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
    · unfold valRun
      have hd := mem_keys4_lt hk
      dsimp only
      split_ifs <;> first | exact hstep _ | exact lookRun_le h _ _ _ _ _ | omega
    · unfold valNext
      have hs := mem_keys3_lt hk
      dsimp only
      split_ifs <;> first | exact hnext _ | exact lookNext_le h _ _ _ _ | omega

theorem length_nodeTable (e : List ℕ) (st : List (List ℕ)) :
    (nodeTable nG nS nD mulT actT stepT nextT e st).length = 2 * (nG * (nS * nD)) + 2 * (nG * nS) := by
  simp [nodeTable, length_keys4, length_keys3]

/-- **The size of the tables after some steps**: at most `2 (m (T + 1) + 1)` for `m` steps, with
`T = 2 (L (size V + 1) + 1)` and `L` the length of a table. -/
theorem dirTables_size_le {V : ℕ} (hstep : ∀ k, stepP.run k ≤ V) (hnext : ∀ k, nextP.run k ≤ V) (hD : nD ≤ V)
    (hS : nS ≤ V) (consumed : List (List ℕ)) :
    (listBitEncoding 𝐋).size (stateAfter (dirClientP nG nS nD mulP actP stepP nextP).run [] consumed) ≤
      2 * (consumed.length * (2 * ((2 * (nG * (nS * nD)) + 2 * (nG * nS)) * (Nat.size V + 1) + 1) + 1) + 1) := by
  have hst : ∀ l : List (List ℕ), ∀ st : List (List ℕ), DirTablesBelow V st →
      (∀ t ∈ st, t.length = 2 * (nG * (nS * nD)) + 2 * (nG * nS)) →
      DirTablesBelow V (l.foldl (fun st e => dirTableStep nG nS nD mulP.run actP.run stepP.run nextP.run (st, e)) st) ∧
        (∀ t ∈ l.foldl (fun st e => dirTableStep nG nS nD mulP.run actP.run stepP.run nextP.run (st, e)) st,
          t.length = 2 * (nG * (nS * nD)) + 2 * (nG * nS)) ∧
        (l.foldl (fun st e => dirTableStep nG nS nD mulP.run actP.run stepP.run nextP.run (st, e)) st).length =
          st.length + l.length := by
    intro l
    induction l with
    | nil => intro st h hl; exact ⟨h, hl, by simp⟩
    | cons e l ih =>
        intro st h hl
        simp only [List.foldl_cons]
        obtain ⟨h1, h2, h3⟩ := ih _ (dirTablesBelow_step (mulT := mulP.run) (actT := actP.run) hstep hnext hD hS h e) (by
          intro t ht
          simp only [dirTableStep, List.mem_append, List.mem_singleton] at ht
          rcases ht with ht | rfl
          · exact hl t ht
          · exact length_nodeTable (mulT := mulP.run) (actT := actP.run) _ _)
        refine ⟨h1, h2, ?_⟩
        rw [h3]
        simp [dirTableStep]
        omega
  obtain ⟨h1, h2, h3⟩ := hst consumed [] (fun t ht => by simp at ht) (fun t ht => by simp at ht)
  unfold stateAfter
  simp only [dirClientP_run]
  refine le_trans (listBitEncoding_size_le _ _ (2 * ((2 * (nG * (nS * nD)) + 2 * (nG * nS)) * (Nat.size V + 1) + 1))
    fun t ht => ?_) ?_
  · refine le_trans (listBitEncoding_size_le _ _ (Nat.size V) fun v hv => ?_) ?_
    · rw [natBitEncoding_size_eq_natSize]
      exact Nat.size_le_size (h1 t ht v hv)
    · rw [h2 t ht]
  · rw [h3]
    simp

/-- **The cap of the fold holds** when the bound of `dirTables_size_le` at the number of the entries fits the cap. -/
theorem dirTables_cap {I : Type} {eI : BitEncoding I} {entriesP : Program I (List (List ℕ)) eI (listBitEncoding 𝐋)}
    {c dd V : ℕ} (hstep : ∀ k, stepP.run k ≤ V) (hnext : ∀ k, nextP.run k ≤ V) (hD : nD ≤ V) (hS : nS ≤ V) (x : I)
    (hfit : 2 * ((entriesP.run x).length * (2 * ((2 * (nG * (nS * nD)) + 2 * (nG * nS)) * (Nat.size V + 1) + 1) + 1) +
      1) ≤ c * (eI.size x + 1) ^ dd) :
    ∀ consumed remaining, entriesP.run x = consumed ++ remaining →
      (listBitEncoding 𝐋).size (stateAfter (dirClientP nG nS nD mulP actP stepP nextP).run [] consumed) ≤
        c * (eI.size x + 1) ^ dd := by
  intro consumed remaining h
  refine le_trans (dirTables_size_le hstep hnext hD hS consumed) (le_trans ?_ hfit)
  have hl : consumed.length ≤ (entriesP.run x).length := by rw [h, List.length_append]; omega
  have := Nat.mul_le_mul_right (2 * ((2 * (nG * (nS * nD)) + 2 * (nG * nS)) * (Nat.size V + 1) + 1) + 1) hl
  omega

end Size

end SymPlGH.Paper.Section14Record
