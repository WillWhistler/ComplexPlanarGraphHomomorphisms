module

public import SymPlGH.Even.Direct.Compile.CompileProgramWindows

/-!
# The pass computing the windows of a word program

See Section 14. The windows of all nodes of a word program (`windowsOf`) are computed by
one threaded fold over its nodes (`windowsProgram`). Every window of the fold state has lists of at
most `n + b` letters, `n` the size of the input, each letter of at most `n` bits, so the state after
any prefix is bounded by a cubic polynomial in `n` (`windows_prefixBound`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.CompileProg

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct

/-- The bit encoding of a window information. -/
abbrev WIB : BitEncoding WInfo := prodBitEncoding RB (prodBitEncoding RB BB)
/-- The bit encoding of a list of window informations. -/
abbrev wIsB : BitEncoding (List WInfo) := listBitEncoding WIB
/-- The bit encoding of a node code. -/
abbrev CodeB : BitEncoding (ℕ × ℕ × ℕ) := prodBitEncoding NB (prodBitEncoding NB NB)

/-- Read a node of a word program as its code (the same bits). -/
def wordNodeCodeProgram : Program (WordNode ℕ ℕ) (ℕ × ℕ × ℕ) wordNodeBits CodeB :=
  Structured.Program.ofEncodedWord CodeB (encodeAsBits wordNodeBits) wordNodeCode fun _ => rfl

/-- Running the program `wordNodeCodeProgram` on `x` returns `wordNodeCode x`. -/
@[simp] theorem wordNodeCodeProgram_run (x : WordNode ℕ ℕ) : wordNodeCodeProgram.run x = wordNodeCode x := rfl

/-- The window of a node from its code. -/
def wstepCode (b : ℕ) (get : ℕ → WInfo) (c : ℕ × ℕ × ℕ) : WInfo :=
  if c.1 = 1 then wstep b get (.letter c.2.1 false)
  else if c.1 = 2 then wstep b get (.letter c.2.1 true)
  else if c.1 = 3 then wstep b get (.cat c.2.1 c.2.2)
  else if c.1 = 4 then wstep b get (.dual c.2.1)
  else wstep b get .empty

/-- The window step on a node code is the window step on the node. -/
theorem wstepCode_code (b : ℕ) (get : ℕ → WInfo) (x : WordNode ℕ ℕ) :
    wstepCode b get (wordNodeCode x) = wstep b get x := by
  rcases x with _ | ⟨a,_ | _⟩ | ⟨x,y⟩ | x <;> rfl

section Step

variable (b : ℕ)

/-- The context of the window step: the windows so far and a code. -/
abbrev WCtxB : BitEncoding (List WInfo × (ℕ × ℕ × ℕ)) := prodBitEncoding wIsB CodeB

/-- The window of an address. -/
def getWin (i : Program (List WInfo × (ℕ × ℕ × ℕ)) ℕ (WCtxB) NB) :
    Program (List WInfo × (ℕ × ℕ × ℕ)) WInfo (WCtxB) WIB :=
  (selectFramedListGetD WIB (winfo b [])).comp (i.fanout (projectFirst wIsB CodeB))

/-- Running the program `getWin b i` on `x` returns `x.1.getD (i.run x) (winfo b [])`. -/
@[simp] theorem getWin_run (i : Program (List WInfo × (ℕ × ℕ × ℕ)) ℕ (WCtxB) NB) (x : List WInfo × (ℕ × ℕ × ℕ)) :
    (getWin b i).run x = x.1.getD (i.run x) (winfo b []) := by
  simp [getWin, selectFramedListGetD_run, projectFirst_run, List.getD_eq_getElem?_getD]

/-- Take the first `b` entries of a computed list. -/
def takeB {I : Type} {eI : BitEncoding I} (l : Program I (List (ℕ × Bool)) eI RB) : Program I (List (ℕ × Bool)) eI RB :=
  (takeFramedList PB).comp ((constant eI NB b).fanout l)

/-- Running the program `takeB b l` on `i` returns `(l.run i).take b`. -/
@[simp] theorem takeB_run {I : Type} {eI : BitEncoding I} (l : Program I (List (ℕ × Bool)) eI RB) (i : I) :
    (takeB b l).run i = (l.run i).take b := by
  simp [takeB, constant_run]

/-- Boolean negation. -/
def notP {I : Type} {eI : BitEncoding I} (c : Program I Bool eI BB) : Program I Bool eI BB :=
  (ofFiniteDomain BB BB not).comp c

/-- Running the program `notP c` on `i` returns `!c.run i`. -/
@[simp] theorem notP_run {I : Type} {eI : BitEncoding I} (c : Program I Bool eI BB) (i : I) :
    (notP c).run i = !c.run i := rfl

/-- Conjunction. -/
def andP {I : Type} {eI : BitEncoding I} (c d : Program I Bool eI BB) : Program I Bool eI BB :=
  andBoolProgram.comp (c.fanout d)

/-- Running the program `andP c d` on `i` returns `(c.run i && d.run i)`. -/
@[simp] theorem andP_run {I : Type} {eI : BitEncoding I} (c d : Program I Bool eI BB) (i : I) :
    (andP c d).run i = (c.run i && d.run i) := by
  simp [andP]

/-- **The window of a node**, input `(windows, code)`. -/
def wstepProgram : Program (List WInfo × (ℕ × ℕ × ℕ)) WInfo (WCtxB) WIB :=
  let I := WCtxB
  let tag : Program _ ℕ I NB := (projectFirst NB _).comp (projectSecond wIsB CodeB)
  let a : Program _ ℕ I NB := (projectFirst NB NB).comp ((projectSecond NB _).comp (projectSecond wIsB CodeB))
  let c : Program _ ℕ I NB := (projectSecond NB NB).comp ((projectSecond NB _).comp (projectSecond wIsB CodeB))
  let isTag (t : ℕ) : Program _ Bool I BB := equal.comp (tag.fanout (constant I NB t))
  let letterW : Program _ (List (ℕ × Bool)) I RB :=
    takeB b ((singletonFramedList PB).comp (a.fanout (isTag 2)))
  let letterI : Program _ WInfo I WIB := letterW.fanout (letterW.fanout (constant I BB (decide (1 ≤ b))))
  let gx : Program _ WInfo I WIB := getWin b a
  let gy : Program _ WInfo I WIB := getWin b c
  let pre (g : Program _ WInfo I WIB) : Program _ (List (ℕ × Bool)) I RB := (projectFirst RB _).comp g
  let suf (g : Program _ WInfo I WIB) : Program _ (List (ℕ × Bool)) I RB :=
    (projectFirst RB BB).comp ((projectSecond RB _).comp g)
  let sh (g : Program _ WInfo I WIB) : Program _ Bool I BB := (projectSecond RB BB).comp ((projectSecond RB _).comp g)
  let len (l : Program _ (List (ℕ × Bool)) I RB) : Program _ ℕ I NB := (lengthFramedList PB).comp l
  let catI : Program _ WInfo I WIB :=
    (ifProgram (sh gx) (takeB b ((appendFramedList PB).comp ((pre gx).fanout (pre gy)))) (pre gx)).fanout
      ((ifProgram (sh gy) (takeB b ((appendFramedList PB).comp ((suf gy).fanout (suf gx)))) (suf gy)).fanout
        (andP (andP (sh gx) (sh gy)) (notP (lessThan.comp ((constant I NB b).fanout
          (add.comp ((len (pre gx)).fanout (len (pre gy)))))))))
  let dualI : Program _ WInfo I WIB :=
    ((mapFramedList matePort).comp (suf gx)).fanout (((mapFramedList matePort).comp (pre gx)).fanout (sh gx))
  let emptyI : Program _ WInfo I WIB := constant I WIB ([],[],true)
  ifProgram (isTag 1) letterI (ifProgram (isTag 2) letterI (ifProgram (isTag 3) catI (ifProgram (isTag 4) dualI emptyI)))

/-- Mapping the mate program is flipping the ports. -/
theorem map_matePort (l : List (ℕ × Bool)) : l.map matePort.run = l.map flipL :=
  List.map_congr_left fun p _ => matePort_run p

/-- The negation of `x < y` is `y ≤ x`. -/
theorem not_decide_lt (x y : ℕ) : (!decide (x < y)) = decide (y ≤ x) := by
  by_cases h : x < y
  · simp [h]
  · simp [h]; omega

/-- A sum of values bounded by `c` is at most the length times `c`. -/
theorem sum_map_le_mul {α : Type} (f : α → ℕ) (c : ℕ) : ∀ (l : List α), (∀ a ∈ l, f a ≤ c) → (l.map f).sum ≤ l.length * c
  | [], _ => by simp
  | a :: l, h => by
    have := sum_map_le_mul f c l fun x hx => h x (by simp [hx])
    have ha := h a (by simp)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

/-- Running the program `wstepProgram b` on `(acc,c)` returns `wstepCode b (fun i => acc.getD i
(winfo b [])) c`. -/
theorem wstepProgram_run (acc : List WInfo) (c : ℕ × ℕ × ℕ) :
    (wstepProgram b).run (acc,c) = wstepCode b (fun i => acc.getD i (winfo b [])) c := by
  obtain ⟨t,a,c⟩ := c
  simp only [wstepProgram, wstepCode, ifProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, equal_run, constant_run, getWin_run, takeB_run, singletonFramedList_run,
    appendFramedList_run, andP_run, notP_run, lessThan_run, add_run, lengthFramedList_run, mapFramedList_run,
    map_matePort]
  by_cases h1 : t = 1
  · subst h1; simp [wstep]
  · by_cases h2 : t = 2
    · subst h2; simp [wstep]
    · by_cases h3 : t = 3
      · subst h3
        simp only [wstep]
        simp
        rw [not_decide_lt]
      · by_cases h4 : t = 4
        · subst h4; simp [wstep]
        · simp [h1, h2, h3, h4, wstep]

/-- **One step of the pass**, input `(windows, node)`. -/
def windowsStepProgram : Program (List WInfo × WordNode ℕ ℕ) (List WInfo) (prodBitEncoding wIsB wordNodeBits) wIsB :=
  (appendFramedList WIB).comp ((projectFirst wIsB wordNodeBits).fanout ((singletonFramedList WIB).comp
    ((wstepProgram b).comp ((projectFirst wIsB wordNodeBits).fanout
      (wordNodeCodeProgram.comp (projectSecond wIsB wordNodeBits))))))

/-- Running the program `windowsStepProgram b` on `(acc,x)` returns `windowsStep b acc x`. -/
theorem windowsStepProgram_run (acc : List WInfo) (x : WordNode ℕ ℕ) :
    (windowsStepProgram b).run (acc,x) = windowsStep b acc x := by
  simp only [windowsStepProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    wordNodeCodeProgram_run, wstepProgram_run, wstepCode_code, singletonFramedList_run, appendFramedList_run]
  rfl

end Step

/-! ## The size of the windows -/

/-- A window with lists of at most `L` letters, each of at most `m` bits. -/
def WinOK (m L : ℕ) (i : WInfo) : Prop :=
  i.1.length ≤ L ∧ i.2.1.length ≤ L ∧ (∀ a ∈ i.1, natBitEncoding.size a.1 ≤ m) ∧ ∀ a ∈ i.2.1, natBitEncoding.size a.1 ≤ m

/-- Reading a bounded window information with default gives a bounded one. -/
theorem winOK_get {m L : ℕ} {acc : List WInfo} (h : ∀ i ∈ acc, WinOK m L i) (j : ℕ) {b : ℕ} :
    WinOK m L (acc.getD j (winfo b [])) := by
  rw [List.getD_eq_getElem?_getD]
  cases hj : acc[j]? with
  | none => simp [WinOK, winfo]
  | some i => exact h i (List.mem_of_getElem? hj)

/-- A window step with bounded inputs gives bounded window information. -/
theorem wstep_ok {m L b : ℕ} (hb : b ≤ L) {get : ℕ → WInfo} (hg : ∀ j, WinOK m L (get j)) (x : WordNode ℕ ℕ)
    (hx : ∀ a o, x = .letter a o → natBitEncoding.size a ≤ m) : WinOK m L (wstep b get x) := by
  cases x with
  | empty => simp [wstep, WinOK]
  | letter a o =>
    have := hx a o rfl
    refine ⟨?_,?_,?_,?_⟩ <;> simp only [wstep]
    · exact (List.length_take_le _ _).trans hb
    · exact (List.length_take_le _ _).trans hb
    · intro q hq; rw [List.mem_of_mem_take hq |> List.mem_singleton.mp]; exact this
    · intro q hq; rw [List.mem_of_mem_take hq |> List.mem_singleton.mp]; exact this
  | cat x y =>
    obtain ⟨a1,a2,a3,a4⟩ := hg x
    obtain ⟨b1,b2,b3,b4⟩ := hg y
    refine ⟨?_,?_,?_,?_⟩ <;> simp only [wstep]
    · split
      · exact (List.length_take_le _ _).trans hb
      · exact a1
    · split
      · exact (List.length_take_le _ _).trans hb
      · exact b2
    · split
      · intro q hq
        rcases List.mem_append.mp (List.mem_of_mem_take hq) with h | h
        · exact a3 q h
        · exact b3 q h
      · exact a3
    · split
      · intro q hq
        rcases List.mem_append.mp (List.mem_of_mem_take hq) with h | h
        · exact b4 q h
        · exact a4 q h
      · exact b4
  | dual x =>
    obtain ⟨a1,a2,a3,a4⟩ := hg x
    refine ⟨?_,?_,?_,?_⟩ <;> simp only [wstep, List.length_map]
    · exact a2
    · exact a1
    · intro q hq
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
      exact a4 r hr
    · intro q hq
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
      exact a3 r hr

/-- Folding the window step keeps the window informations bounded. -/
theorem windowsFold_ok {m L b : ℕ} (hb : b ≤ L) : ∀ (xs : List (WordNode ℕ ℕ)) (acc : List WInfo),
    (∀ i ∈ acc, WinOK m L i) → (∀ x ∈ xs, ∀ a o, x = .letter a o → natBitEncoding.size a ≤ m) →
    (∀ i ∈ xs.foldl (windowsStep b) acc, WinOK m L i) ∧ (xs.foldl (windowsStep b) acc).length = acc.length + xs.length
  | [], acc, h, _ => ⟨h,rfl⟩
  | x :: xs, acc, h, hx => by
    have h' : ∀ i ∈ windowsStep b acc x, WinOK m L i := by
      intro i hi
      rcases List.mem_append.mp hi with hi | hi
      · exact h i hi
      · rw [List.mem_singleton.mp hi]
        exact wstep_ok hb (fun j => winOK_get h j) x (hx x (by simp))
    obtain ⟨g1,g2⟩ := windowsFold_ok hb xs _ h' (fun y hy => hx y (by simp [hy]))
    refine ⟨g1,?_⟩
    rw [List.foldl_cons, g2]
    simp [windowsStep]
    omega

/-- A bounded window information has bit size linear in the bound and in `m`. -/
theorem winSize_le {m L : ℕ} {i : WInfo} (h : WinOK m L i) : WIB.size i ≤ 30 * (L + 1) * (m + 1) := by
  obtain ⟨a1,a2,a3,a4⟩ := h
  have r1 : RB.size i.1 ≤ 2 * (i.1.length * (2 * m + 2 + 1) + 1) := listBitEncoding_size_le _ _ _ (by
    intro q hq
    simp only [prodBitEncoding_size, boolBitEncoding_size]
    have := a3 q hq
    omega)
  have r2 : RB.size i.2.1 ≤ 2 * (i.2.1.length * (2 * m + 2 + 1) + 1) := listBitEncoding_size_le _ _ _ (by
    intro q hq
    simp only [prodBitEncoding_size, boolBitEncoding_size]
    have := a4 q hq
    omega)
  have e : WIB.size i = 2 * RB.size i.1 + 1 + (2 * RB.size i.2.1 + 1 + 1) := by
    simp only [prodBitEncoding_size, boolBitEncoding_size]
  have m1 : i.1.length * (2 * m + 2 + 1) ≤ L * (2 * m + 3) := Nat.mul_le_mul a1 (le_refl _)
  have m2 : i.2.1.length * (2 * m + 2 + 1) ≤ L * (2 * m + 3) := Nat.mul_le_mul a2 (le_refl _)
  have : 8 * (L * (2 * m + 3)) + 12 ≤ 30 * (L + 1) * (m + 1) := by nlinarith
  omega

/-- The constant of the prefix bound of the windows pass. -/
def windowsConstant (b : ℕ) : ℕ := 100 * (b + 2) ^ 2

/-- The intermediate states of the window fold are bounded by a monomial in the input size. -/
theorem windows_prefixBound (b : ℕ) :
    TM2ThreadedListFold.IntermediateStateSizeBound wIsB wordNodeBits (windowsStepProgram b).run
      (monomialMajorant (windowsConstant b) 3) := by
  intro acc entries consumed remaining hsplit
  have hin : (TM2ThreadedListFold.inputEncoding wIsB wordNodeBits).size (acc,entries) =
      2 * wIsB.size acc + 1 + (listBitEncoding wordNodeBits).size entries := prodBitEncoding_size _ _ _
  generalize (TM2ThreadedListFold.inputEncoding wIsB wordNodeBits).size (acc,entries) = n at hin ⊢
  have run : TM2ThreadedListFold.stateAfter (windowsStepProgram b).run acc consumed = consumed.foldl (windowsStep b) acc := by
    simp only [TM2ThreadedListFold.stateAfter, windowsStepProgram_run]
  rw [run]
  have hacc : ∀ i ∈ acc, WinOK n (n + b) i := by
    intro i hi
    have h1 : WIB.size i ≤ wIsB.size acc := elementSize_le_listBitEncodingSize WIB hi
    have e : WIB.size i = 2 * RB.size i.1 + 1 + (2 * RB.size i.2.1 + 1 + boolBitEncoding.size i.2.2) := by
      simp only [prodBitEncoding_size]
    have l1 : i.1.length ≤ RB.size i.1 := length_le_listBitEncodingSize PB i.1
    have l2 : i.2.1.length ≤ RB.size i.2.1 := length_le_listBitEncodingSize PB i.2.1
    refine ⟨by omega,by omega,fun q hq => ?_,fun q hq => ?_⟩
    · have : PB.size q ≤ RB.size i.1 := elementSize_le_listBitEncodingSize PB hq
      have e2 : PB.size q = 2 * natBitEncoding.size q.1 + 1 + boolBitEncoding.size q.2 := prodBitEncoding_size _ _ _
      omega
    · have : PB.size q ≤ RB.size i.2.1 := elementSize_le_listBitEncodingSize PB hq
      have e2 : PB.size q = 2 * natBitEncoding.size q.1 + 1 + boolBitEncoding.size q.2 := prodBitEncoding_size _ _ _
      omega
  have hent : ∀ x ∈ consumed, ∀ a o, x = WordNode.letter a o → natBitEncoding.size a ≤ n := by
    intro x hx a o hxa
    have hx' : x ∈ entries := by rw [hsplit]; exact List.mem_append_left _ hx
    have h1 : wordNodeBits.size x ≤ (listBitEncoding wordNodeBits).size entries :=
      elementSize_le_listBitEncodingSize wordNodeBits hx'
    have e : wordNodeBits.size x = CodeB.size (wordNodeCode x) := rfl
    subst hxa
    have e2 : CodeB.size (wordNodeCode (WordNode.letter a o)) =
        2 * natBitEncoding.size (wordNodeCode (WordNode.letter a o)).1 + 1 +
          (2 * natBitEncoding.size (wordNodeCode (WordNode.letter a o)).2.1 + 1 +
            natBitEncoding.size (wordNodeCode (WordNode.letter a o)).2.2) := by
      simp only [prodBitEncoding_size]
    have e3 : (wordNodeCode (WordNode.letter a o)).2.1 = a := by cases o <;> rfl
    rw [e3] at e2
    omega
  obtain ⟨g1,g2⟩ := windowsFold_ok (m := n) (L := n + b) (b := b) (by omega) consumed acc hacc hent
  have hsz : wIsB.size (consumed.foldl (windowsStep b) acc) ≤ 2 * (((consumed.foldl (windowsStep b) acc).map WIB.size).sum +
      (consumed.foldl (windowsStep b) acc).length + 1) :=
    listSize_le_sum WIB WIB.size (fun _ => le_refl _) (consumed.foldl (windowsStep b) acc)
  have hsum : ((consumed.foldl (windowsStep b) acc).map WIB.size).sum ≤
      (consumed.foldl (windowsStep b) acc).length * (30 * (n + b + 1) * (n + 1)) := by
    exact sum_map_le_mul _ _ _ fun i hi => winSize_le (g1 i hi)
  have hl : acc.length + consumed.length ≤ n := by
    have := length_le_listBitEncodingSize WIB acc
    have h2 := length_le_listBitEncodingSize wordNodeBits entries
    have : consumed.length ≤ entries.length := by rw [hsplit]; simp
    have : acc.length ≤ wIsB.size acc := length_le_listBitEncodingSize WIB acc
    omega
  rw [g2] at hsum hsz
  have k1 : (acc.length + consumed.length) * (30 * (n + b + 1) * (n + 1)) ≤ n * (30 * (n + b + 1) * (n + 1)) :=
    Nat.mul_le_mul hl (le_refl _)
  have k2 : 2 * (n * (30 * (n + b + 1) * (n + 1)) + n + 1) ≤ windowsConstant b * (n + 1) ^ 3 := by
    unfold windowsConstant
    have q1 : n + b + 1 ≤ (b + 1) * (n + 1) := by nlinarith
    have q2 : n * (30 * (n + b + 1) * (n + 1)) ≤ 30 * ((b + 1) * (n + 1) ^ 3) :=
      calc n * (30 * (n + b + 1) * (n + 1)) ≤ (n + 1) * (30 * ((b + 1) * (n + 1)) * (n + 1)) :=
            Nat.mul_le_mul (by omega) (Nat.mul_le_mul (Nat.mul_le_mul (le_refl _) q1) (le_refl _))
        _ = 30 * ((b + 1) * (n + 1) ^ 3) := by ring
    have q3 : n + 1 ≤ (n + 1) ^ 3 :=
      calc (n + 1) = (n + 1) ^ 1 := (pow_one (n + 1)).symm
        _ ≤ (n + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have q4 : n + 1 ≤ (b + 1) * (n + 1) ^ 3 := q3.trans (Nat.le_mul_of_pos_left _ (by omega))
    have q5 : 62 * ((b + 1) * (n + 1) ^ 3) ≤ 100 * (b + 2) ^ 2 * (n + 1) ^ 3 := by
      have h62 : 62 * (b + 1) ≤ 100 * (b + 2) ^ 2 := by nlinarith
      calc 62 * ((b + 1) * (n + 1) ^ 3) = (62 * (b + 1)) * (n + 1) ^ 3 := by ring
        _ ≤ 100 * (b + 2) ^ 2 * (n + 1) ^ 3 := Nat.mul_le_mul h62 (le_refl _)
    generalize (b + 1) * (n + 1) ^ 3 = Z at q2 q4 q5
    generalize n * (30 * (n + b + 1) * (n + 1)) = W at q2 ⊢
    generalize 100 * (b + 2) ^ 2 * (n + 1) ^ 3 = V at q5 ⊢
    omega
  calc wIsB.size (consumed.foldl (windowsStep b) acc)
      ≤ 2 * (((consumed.foldl (windowsStep b) acc).map WIB.size).sum + (acc.length + consumed.length) + 1) := hsz
    _ ≤ windowsConstant b * (n + 1) ^ 3 := by omega
    _ = (monomialMajorant (windowsConstant b) 3).eval n := by rw [monomialMajorant_eval]

/-- **The windows of a word program**, by one pass over its nodes. -/
def windowsProgram (b : ℕ) : Program WordProgram (List WInfo) (listBitEncoding wordNodeBits) wIsB :=
  (threadedListFold wIsB wordNodeBits (windowsStepProgram b) (windowsConstant b) 3 (windows_prefixBound b)).comp
    ((constant _ wIsB []).fanout (Program.identity _))

/-- Running the program `windowsProgram b` on `ws` returns `windowsOf b ws`. -/
theorem windowsProgram_run (b : ℕ) (ws : WordProgram) : (windowsProgram b).run ws = windowsOf b ws := by
  simp only [windowsProgram, Program.comp_run, Program.fanout_run, constant_run, Program.identity_run,
    threadedListFold_run, TM2ThreadedListFold.foldWords]
  simp only [windowsStepProgram_run]
  rfl

end SymPlGH.Record.Direct.CompileProg
