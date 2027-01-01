module

public import SymPlGH.Even.Direct.RetireRunProgram
public import SymPlGH.Even.Direct.Replay.ReplayPolynomial
public import SymPlGH.Even.Direct.RetireKeeps

/-!
# The cap of the retirement run

Lemma 14.23, Lemma 14.34: every
number written in a replay state is below two to its encoded length (`MacroState.numbersBelow_size`), so along the
retirement of a state that writes the live map every state fits a cubic cap in the encoded length of the state: its
objects stay below a multiple of those of the state (`ReplayTable.retireRun_potential`), its numbers below one bound
read off the state and the table, and the nesting record within its ports (`ReplayTable.macroState_size_le`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured

/-! ## The numbers of a state -/

/-- A number is below two to the length of its encoding. -/
theorem le_two_pow_of_natSize {v S : ℕ} (h : natBitEncoding.size v ≤ S) : v ≤ 2 ^ S := by
  rw [natBitEncoding_size_eq_natSize] at h
  exact (Nat.lt_size_self v).le.trans (Nat.pow_le_pow_right (by norm_num) h)

/-- The numbers of a token are below two to its encoded length. -/
theorem token_le_two_pow {t : Token} {S : ℕ} (h : tokenBits.size t ≤ S) :
    t.1 ≤ 2 ^ S ∧ t.2.1 ≤ 2 ^ S ∧ t.2.2.1 ≤ 2 ^ S ∧ t.2.2.2 ≤ 2 ^ S := by
  obtain ⟨a,b,c,d⟩ := t
  simp only [tokenBits, prodBitEncoding_size] at h
  refine ⟨le_two_pow_of_natSize ?_, le_two_pow_of_natSize ?_, le_two_pow_of_natSize ?_, le_two_pow_of_natSize ?_⟩ <;>
    dsimp only <;> omega

/-- The numbers of a recipe are below two to its encoded length. -/
theorem Expr.numbersBelow_of_size (e : Expr) {S : ℕ} (h : exprBits.size e ≤ S) : e.NumbersBelow (2 ^ S) := by
  intro t ht
  have ht' : tokenBits.size t ≤ exprBits.size e := by
    change tokenBits.size t ≤ (listBitEncoding tokenBits).size e.serialize
    exact SymPlGH.elementSize_le_listBitEncodingSize tokenBits ht
  exact token_le_two_pow (ht'.trans h)

/-- **Every number written in a replay state is below two to its encoded length.** -/
theorem MacroState.numbersBelow_size (m : MacroState) : m.NumbersBelow (2 ^ macroStateBits.size m) := by
  have total : macroStateBits.size m =
      2 * (2 * (listBitEncoding wordNodeBits).size m.1.1 + 1 +
        (2 * (listBitEncoding (prodBitEncoding natBitEncoding natBitEncoding)).size m.1.2.1 + 1 +
          (listBitEncoding macroVertexBits).size m.1.2.2)) + 1 +
      (2 * (listBitEncoding wiringEventBits).size m.wiring + 1 +
        (2 * (listBitEncoding (prodBitEncoding natBitEncoding natBitEncoding)).size m.strands + 1 +
          (2 * (listBitEncoding exprBits).size m.probes + 1 +
            (listBitEncoding (prodBitEncoding natBitEncoding
              (optionBitEncoding (prodBitEncoding natBitEncoding natBitEncoding)))).size m.nesting))) := by
    simp only [macroStateBits, macroBits, prodBitEncoding_size]
  refine ⟨fun nd hnd => ?_,fun r hr => ?_,fun v hv => ?_,fun ev hev => ?_,fun st hst => ?_,fun e he => ?_,
    fun ne hne => ?_⟩
  · have h1 := SymPlGH.elementSize_le_listBitEncodingSize wordNodeBits hnd
    have h2 : wordNodeBits.size nd =
        (prodBitEncoding natBitEncoding (prodBitEncoding natBitEncoding natBitEncoding)).size (wordNodeCode nd) := rfl
    simp only [prodBitEncoding_size] at h2
    exact ⟨le_two_pow_of_natSize (by omega),le_two_pow_of_natSize (by omega),le_two_pow_of_natSize (by omega)⟩
  · have h1 := SymPlGH.elementSize_le_listBitEncodingSize (prodBitEncoding natBitEncoding natBitEncoding) hr
    simp only [prodBitEncoding_size] at h1
    exact ⟨le_two_pow_of_natSize (by omega),le_two_pow_of_natSize (by omega)⟩
  · have h1 := SymPlGH.elementSize_le_listBitEncodingSize macroVertexBits hv
    have h1' : macroVertexBits.size v = 2 * (sumBitEncoding natBitEncoding exprBits).size v.1 + 1 +
        (listBitEncoding (prodBitEncoding natBitEncoding boolBitEncoding)).size v.2 := by
      simp only [macroVertexBits, prodBitEncoding_size]
    refine ⟨fun l hl => ?_,fun e he => ?_,fun p hp => ?_⟩
    · rw [hl, sumBitEncoding_size_inl] at h1'
      exact le_two_pow_of_natSize (by omega)
    · rw [he, sumBitEncoding_size_inr] at h1'
      exact Expr.numbersBelow_of_size e (by omega)
    · have h2 := SymPlGH.elementSize_le_listBitEncodingSize (prodBitEncoding natBitEncoding boolBitEncoding) hp
      simp only [prodBitEncoding_size] at h2
      exact le_two_pow_of_natSize (by omega)
  · have h1 := SymPlGH.elementSize_le_listBitEncodingSize wiringEventBits hev
    have h1' : wiringEventBits.size ev = 2 * natBitEncoding.size ev.1 + 1 +
        (listBitEncoding (prodBitEncoding natBitEncoding (prodBitEncoding natBitEncoding natBitEncoding))).size
          ev.2 := by
      simp only [wiringEventBits, prodBitEncoding_size]
    refine ⟨le_two_pow_of_natSize (by omega),fun iv hiv => ?_⟩
    have h2 := SymPlGH.elementSize_le_listBitEncodingSize
      (prodBitEncoding natBitEncoding (prodBitEncoding natBitEncoding natBitEncoding)) hiv
    simp only [prodBitEncoding_size] at h2
    exact ⟨le_two_pow_of_natSize (by omega),le_two_pow_of_natSize (by omega),le_two_pow_of_natSize (by omega)⟩
  · have h1 := SymPlGH.elementSize_le_listBitEncodingSize (prodBitEncoding natBitEncoding natBitEncoding) hst
    simp only [prodBitEncoding_size] at h1
    exact ⟨le_two_pow_of_natSize (by omega),le_two_pow_of_natSize (by omega)⟩
  · have h1 := SymPlGH.elementSize_le_listBitEncodingSize exprBits he
    exact Expr.numbersBelow_of_size e (by omega)
  · have h1 := SymPlGH.elementSize_le_listBitEncodingSize (prodBitEncoding natBitEncoding
      (optionBitEncoding (prodBitEncoding natBitEncoding natBitEncoding))) hne
    simp only [prodBitEncoding_size] at h1
    refine ⟨le_two_pow_of_natSize (by omega),fun p hp => ?_⟩
    rw [hp, optionBitEncoding_size_some, prodBitEncoding_size] at h1
    exact ⟨le_two_pow_of_natSize (by omega),le_two_pow_of_natSize (by omega)⟩

/-- The port count is at most the object count. -/
theorem MacroState.portCount_le_objectCount (m : MacroState) : m.portCount ≤ m.objectCount := by
  unfold MacroState.portCount MacroState.objectCount portList
  rw [List.length_flatMap]
  have : (m.1.2.2.map fun v => (v.2.map Prod.fst).length) = m.1.2.2.map fun v => v.2.length := by
    simp
  rw [this]
  omega

/-- A member of a list of naturals is at most its maximum. -/
theorem le_foldr_max_of_mem {a : ℕ} : ∀ {l : List ℕ}, a ∈ l → a ≤ l.foldr max 0
  | _ :: l, h => by
      rcases List.mem_cons.mp h with rfl | h
      · exact le_max_left _ _
      · exact (le_foldr_max_of_mem h).trans (le_max_right _ _)

/-! ## Every state of the retirement -/

section Run

variable {K : Type} [Field K] [StarRing K] [DecidableEq K] {T : ReplayTable K}

/-- **An induction over every state of the retirement run**: the relation holds from a state that writes the live
map to each state of its run, when it is reflexive, transitive and holds over each step. -/
theorem ReplayTable.retireRun_induction_any {X : T.FoldedExtraction} (ι : K →+* ℂ) (hι : ∀ a, ι (star a) = star (ι a))
    (I : ∀ b, T.IslandCompletion X b) (cand : ∀ b, T.IslandCandidates X b (I b)) (cubes : T.OldWordCubes)
    (apart : ∀ l ∈ T.decoders true, l ∉ T.decoders false) {entrance : MacroState} {M : LiveMap} (col : M.Coloured)
    {hostIn : ℕ → ℕ} {legs : ℕ → List ℕ} (P : MacroState → MacroState → Prop) (refl : ∀ s, P s s)
    (trans : ∀ s₁ s₂ s₃, P s₁ s₂ → P s₂ s₃ → P s₁ s₃)
    (stepDel : ∀ s detached physical old, Shape T entrance M s hostIn legs detached physical old → [] ∈ detached →
      P s (T.deleteBareState s))
    (stepRet : ∀ s detached physical old (t : RootTree) (ω ℓ : ℕ),
      Shape T entrance M s hostIn legs detached physical old → t.legs ∈ detached → ℓ ∈ t.legs →
      t.Good T (macroWord s.1) → (t.nodes T).Subperm s.1.2.2 → ω ∈ T.vacua t.shore →
      P s (T.retireState T.islandLabel s t (X.vacLetter ω) ((I t.shore).chartRaw ω) ω ℓ)) :
    ∀ (n : ℕ) (detached : List (List ℕ)) (s : MacroState) (physical old : List MacroVertex),
      Shape T entrance M s hostIn legs detached physical old → P s (T.retireRun X I n s) := by
  intro n
  induction n with
  | zero => exact fun _ s _ _ _ => refl s
  | succ n ih =>
      intro detached s physical old shape
      rcases ReplayTable.retireStep_spec ι hι I cand apart col shape with
        ⟨-,step⟩ | ⟨hnil,step⟩ | ⟨t,ω,ℓ,tLegs,hℓ,good,sub,hω,range,step⟩
      · simp only [ReplayTable.retireRun,step]
        exact refl s
      · obtain ⟨shape',-⟩ := T.deleteBare_shape entrance M s hostIn legs detached physical old shape hnil
        simp only [ReplayTable.retireRun,step]
        exact trans _ _ _ (stepDel s detached physical old shape hnil) (ih _ _ _ _ shape')
      · obtain ⟨shape',-⟩ := T.retireState_shape entrance M s hostIn legs detached physical old shape t (I _)
          cubes tLegs good sub hℓ hω range
        simp only [ReplayTable.retireRun,step]
        exact trans _ _ _ (stepRet s detached physical old t ω ℓ shape tLegs hℓ good sub hω) (ih _ _ _ _ shape')

/-- The table constants a retirement writes: the island labels, the decoders, the vacua and the letters of the vacua
of both shores. -/
def ReplayTable.retireConst (T : ReplayTable K) (X : T.FoldedExtraction) : ℕ :=
  (T.islandLabels false ++ T.islandLabels true ++ T.decoders false ++ T.decoders true ++ T.vacua false ++
    T.vacua true ++ (T.vacua false ++ T.vacua true).map X.vacLetter).foldr max 0

omit [DecidableEq K] in
/-- The island labels, decoders and vacua are at most the retirement constant. -/
theorem ReplayTable.retireConst_le (X : T.FoldedExtraction) (b : Bool) :
    (∀ l ∈ T.islandLabels b, l ≤ T.retireConst X) ∧ (∀ l ∈ T.decoders b, l ≤ T.retireConst X) ∧
      ∀ ω ∈ T.vacua b, ω ≤ T.retireConst X ∧ X.vacLetter ω ≤ T.retireConst X := by
  refine ⟨fun l hl => le_foldr_max_of_mem ?_,fun l hl => le_foldr_max_of_mem ?_,fun ω hω =>
    ⟨le_foldr_max_of_mem ?_,le_foldr_max_of_mem ?_⟩⟩
  · cases b <;> simp [hl]
  · cases b <;> simp [hl]
  · cases b <;> simp [hω]
  · simp only [List.mem_append, List.mem_map]
    exact Or.inr ⟨ω,by cases b <;> simp [hω],rfl⟩

/-- **The objects, the ports and the numbers along the retirement run** of a state that writes the live map: the
objects plus a hundred times the physical nodes do not grow, nor the ports, and a bound of the numbers that holds at
the state, at the table constants and at the word programs of the run holds at every state of the run. -/
theorem ReplayTable.retireRun_bounds {X : T.FoldedExtraction} (ι : K →+* ℂ) (hι : ∀ a, ι (star a) = star (ι a))
    (I : ∀ b, T.IslandCompletion X b) (cand : ∀ b, T.IslandCandidates X b (I b)) (cubes : T.OldWordCubes)
    (apart : ∀ l ∈ T.decoders true, l ∉ T.decoders false) {entrance : MacroState} {M : LiveMap} (col : M.Coloured)
    {hostIn : ℕ → ℕ} {legs : ℕ → List ℕ} (n : ℕ) {detached : List (List ℕ)} {s : MacroState}
    {physical old : List MacroVertex} (shape : Shape T entrance M s hostIn legs detached physical old) :
    (T.retireRun X I n s).objectCount + 100 * T.physNodeCount (T.retireRun X I n s).1 ≤
        s.objectCount + 100 * T.physNodeCount s.1 ∧
      (T.retireRun X I n s).portCount ≤ s.portCount ∧
      ∀ B, 5 ≤ B → T.retireConst X ≤ B → (T.retireRun X I n s).1.1.length ≤ B → s.portCount ≤ B →
        s.NumbersBelow B → (T.retireRun X I n s).NumbersBelow B := by
  have stepDel : ∀ s detached physical old, Shape T entrance M s hostIn legs detached physical old →
      [] ∈ detached →
      (T.deleteBareState s).objectCount + 100 * T.physNodeCount (T.deleteBareState s).1 ≤
          s.objectCount + 100 * T.physNodeCount s.1 ∧ RetireKeeps s (T.deleteBareState s) ∧
        (T.deleteBareState s).portCount ≤ s.portCount ∧ ∀ B, 5 ≤ B → T.retireConst X ≤ B →
          (T.deleteBareState s).1.1.length ≤ B → s.portCount ≤ B → s.NumbersBelow B →
            (T.deleteBareState s).NumbersBelow B := by
    intro s detached physical old shape hnil
    have cnIn : copyNode T.L [] ∈ s.1.2.2 := shape.nodes.symm.subset
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hnil))))
    have h₁ := T.objectCount_deleteBare s cnIn
    have h₂ := T.physNodeCount_deleteBare s cnIn
    exact ⟨by omega,T.deleteBare_keeps s,T.deleteBare_portCount s,fun _ _ _ _ ha na =>
      T.deleteBare_numbers s na ((T.deleteBare_portCount s).trans ha)⟩
  have stepRet : ∀ s detached physical old (t : RootTree) (ω ℓ : ℕ),
      Shape T entrance M s hostIn legs detached physical old → t.legs ∈ detached → ℓ ∈ t.legs →
      t.Good T (macroWord s.1) → (t.nodes T).Subperm s.1.2.2 → ω ∈ T.vacua t.shore →
      (T.retireState T.islandLabel s t (X.vacLetter ω) ((I t.shore).chartRaw ω) ω ℓ).objectCount +
          100 * T.physNodeCount (T.retireState T.islandLabel s t (X.vacLetter ω) ((I t.shore).chartRaw ω) ω ℓ).1 ≤
          s.objectCount + 100 * T.physNodeCount s.1 ∧
        RetireKeeps s (T.retireState T.islandLabel s t (X.vacLetter ω) ((I t.shore).chartRaw ω) ω ℓ) ∧
        (T.retireState T.islandLabel s t (X.vacLetter ω) ((I t.shore).chartRaw ω) ω ℓ).portCount ≤ s.portCount ∧
        ∀ B, 5 ≤ B → T.retireConst X ≤ B →
          (T.retireState T.islandLabel s t (X.vacLetter ω) ((I t.shore).chartRaw ω) ω ℓ).1.1.length ≤ B →
          s.portCount ≤ B → s.NumbersBelow B →
            (T.retireState T.islandLabel s t (X.vacLetter ω) ((I t.shore).chartRaw ω) ω ℓ).NumbersBelow B := by
    intro s detached physical old t ω ℓ shape' _ hℓ good sub hω
    have h₁ := T.objectCount_retireState T.islandLabel s t (X.vacLetter ω) ((I t.shore).chartRaw ω) ω ℓ sub
    have h₂ := T.physNodeCount_retireState T.islandLabel s t (X.vacLetter ω) ((I t.shore).chartRaw ω) ω ℓ good sub
    have h₃ := T.retireState_growth T.islandLabel s t good (X.vacLetter ω) ((I t.shore).chartRaw ω) ω ℓ
    refine ⟨?_,T.retireState_keeps T.islandLabel s t _ _ _ _,
      T.retireState_portCount T.islandLabel s t good sub _ _ _ _,fun B h5 hΛ' hc ha na => ?_⟩
    · rw [← h₂,Nat.mul_add]
      have h₄ : 101 * (t.nodes T).length = 100 * (t.nodes T).length + (t.nodes T).length := by ring
      omega
    · have wf := shape'.wellFormed
      have ℓP : ℓ ∈ portList (t.nodes T) :=
        List.count_pos_iff.mp (by rw [good.count_inner T (List.mem_append_left _ hℓ)]; omega)
      obtain ⟨r₀,hr₀,-⟩ := List.mem_map.mp (Macro.portList_mem s.1 wf sub ℓP)
      obtain ⟨hisl,hdec,hvac⟩ := T.retireConst_le X t.shore
      refine T.retireState_numbers T.islandLabel s t _ _ _ _ h5 na ((hvac ω hω).2.trans hΛ')
        ((hvac ω hω).1.trans hΛ') (fun e => Macro.address_lt_of_mem s.1 wf hr₀ e) (fun l hl => ?_) hc
        ((T.retireState_portCount T.islandLabel s t good sub _ _ _ _).trans ha) (fun p hp => ?_)
      · rcases RootTree.ownerMap_labels T t (I t.shore) s.1 good hω ℓ l hl with h | h
        · exact (hisl l h).trans hΛ'
        · exact (hdec l h).trans hΛ'
      · obtain ⟨-,inProgram⟩ := good.port_old T hp
        exact Macro.portList_mem s.1 wf sub inProgram
  obtain ⟨h₁,-,h₂,h₃⟩ := ReplayTable.retireRun_induction_any ι hι I cand cubes apart col
    (fun a b => b.objectCount + 100 * T.physNodeCount b.1 ≤ a.objectCount + 100 * T.physNodeCount a.1 ∧
      RetireKeeps a b ∧ b.portCount ≤ a.portCount ∧ ∀ B, 5 ≤ B → T.retireConst X ≤ B → b.1.1.length ≤ B →
        a.portCount ≤ B → a.NumbersBelow B → b.NumbersBelow B)
    (fun a => ⟨le_rfl,RetireKeeps.refl a,le_rfl,fun _ _ _ _ _ h => h⟩)
    (fun a b c h₁ h₂ => ⟨h₂.1.trans h₁.1,h₁.2.1.trans h₂.2.1,h₂.2.2.1.trans h₁.2.2.1,fun B h5 hΛ hc ha na => by
      obtain ⟨more,e⟩ := h₂.2.1.words
      have hb : b.1.1.length ≤ B := by
        have := congrArg List.length e
        rw [List.length_append] at this
        omega
      exact h₂.2.2.2 B h5 hΛ hc (h₁.2.2.1.trans ha) (h₁.2.2.2 B h5 hΛ hb ha na)⟩)
    stepDel stepRet n detached s physical old shape
  exact ⟨h₁,h₂,h₃⟩

/-- The nesting record along the run has at most one entry per port, when the state's has. -/
theorem ReplayTable.retireRun_nested (X : T.FoldedExtraction) (I : ∀ b, T.IslandCompletion X b) (n : ℕ)
    {s : MacroState} (nested : s.nesting.length ≤ (portList s.1.2.2).length) :
    (T.retireRun X I n s).nesting.length ≤ (portList (T.retireRun X I n s).1.2.2).length := by
  rcases ReplayTable.retireRun_nesting X I n s with e | e
  · rw [e]
    exact nested
  · rw [e]
    exact Macro.length_nestingOf_le _

/-- **The cap of the retirement run**: cubic in the encoded length of the state, with the constants of the table. -/
def ReplayTable.retireCap (T : ReplayTable K) (X : T.FoldedExtraction) : CoreProg.RunCap :=
  ⟨2 * (1000 * 101 ^ 2 * (Nat.size (T.retireConst X) + 11)) + 2,3⟩

end Run

namespace CoreProg

open SymPlGH.Record.Direct.CompileProg (NB BB)

variable {K : Type} [Field K] [StarRing K] [DecidableEq K] {T : ReplayTable K}

/-- `101 S + 5` is at most `2 ^ (S + 8)`. -/
theorem mul_le_two_pow (S : ℕ) : 101 * S + 5 ≤ 2 ^ (S + 8) := by
  have h := Nat.lt_two_pow_self (n := S)
  rw [pow_add]
  omega

/-- **Every state of the retirement run fits its cap** (for Lemma 14.13): the run of a state that writes the live
map, with at most one nesting entry per port, stays within the cubic cap of the encoded length of the state. -/
theorem retireRunP_fits {X : T.FoldedExtraction} (ι : K →+* ℂ) (hι : ∀ a, ι (star a) = star (ι a))
    (I : ∀ b, T.IslandCompletion X b) (cand : ∀ b, T.IslandCandidates X b (I b)) (cubes : T.OldWordCubes)
    (apart : ∀ l ∈ T.decoders true, l ∉ T.decoders false) {entrance : MacroState} {M : LiveMap} (col : M.Coloured)
    {hostIn : ℕ → ℕ} {legs : ℕ → List ℕ} {detached : List (List ℕ)} {s : MacroState}
    {physical old : List MacroVertex} (shape : Shape T entrance M s hostIn legs detached physical old)
    (nested : s.nesting.length ≤ (portList s.1.2.2).length) (n : ℕ) :
    runStB.size ((runStep T X I)^[n] (s,false)) ≤
      (T.retireCap X).c * ((prodBitEncoding runStB (listBitEncoding VB)).size ((s,false),s.1.2.2) + 1) ^
        (T.retireCap X).e := by
  set S := macroStateBits.size s with hS
  set Λs := Nat.size (T.retireConst X) with hΛs
  have e1 : ((runStep T X I)^[n] (s,false)).1 = T.retireRun X I n s := runStep_iterate T X I n s
  obtain ⟨hobj,hport,hnum⟩ := T.retireRun_bounds ι hι I cand cubes apart col n shape
  have hsObj : s.objectCount ≤ S := objectCount_le_size s
  have hsPhys : T.physNodeCount s.1 ≤ s.objectCount := physNodeCount_le T s
  have hmObj : (T.retireRun X I n s).objectCount ≤ 101 * S := by omega
  have hpow := mul_le_two_pow S
  have hsPort : s.portCount ≤ S := (s.portCount_le_objectCount).trans hsObj
  have hlenm : (T.retireRun X I n s).1.1.length ≤ (T.retireRun X I n s).objectCount := by
    unfold MacroState.objectCount
    omega
  have hS2 : S ≤ 2 ^ S := (Nat.lt_two_pow_self (n := S)).le
  have hS8 : 2 ^ S ≤ 2 ^ (S + 8) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hnumm := hnum (2 ^ (S + 8) + T.retireConst X) (by omega) (by omega) (by omega) (by omega)
    ((s.numbersBelow_size).mono (by rw [← hS]; omega))
  have hnest := T.retireRun_nested X I n nested
  have hsz := macroState_size_le (T.retireRun X I n s) hnumm hnest
  have hB : Nat.size (2 ^ (S + 8) + T.retireConst X) ≤ S + Λs + 10 := by
    have := replayNatSize_add_le (2 ^ (S + 8)) (T.retireConst X)
    rw [Nat.size_pow] at this
    omega
  have hm1 : macroStateBits.size (T.retireRun X I n s) ≤ 1000 * 101 ^ 2 * (Λs + 11) * (S + 1) ^ 3 := by
    calc macroStateBits.size (T.retireRun X I n s)
        ≤ 1000 * ((T.retireRun X I n s).objectCount + 1) ^ 2 * (Nat.size (2 ^ (S + 8) + T.retireConst X) + 1) := hsz
      _ ≤ 1000 * (101 * (S + 1)) ^ 2 * ((Λs + 11) * (S + 1)) := by
          gcongr
          · omega
          · nlinarith [hB, Nat.zero_le (Λs * S)]
      _ = 1000 * 101 ^ 2 * (Λs + 11) * (S + 1) ^ 3 := by ring
  have hZ : S ≤ (prodBitEncoding runStB (listBitEncoding VB)).size ((s,false),s.1.2.2) := by
    have e2 : (prodBitEncoding runStB (listBitEncoding VB)).size ((s,false),s.1.2.2) =
        2 * runStB.size (s,false) + 1 + (listBitEncoding VB).size s.1.2.2 := prodBitEncoding_size _ _ _
    have e3 : runStB.size (s,false) = 2 * macroStateBits.size s + 1 + BB.size false := prodBitEncoding_size _ _ _
    omega
  have hone : 1 ≤ (S + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
  have hcube : (S + 1) ^ 3 ≤ ((prodBitEncoding runStB (listBitEncoding VB)).size ((s,false),s.1.2.2) + 1) ^ 3 :=
    Nat.pow_le_pow_left (by omega) 3
  have hL : runStB.size ((runStep T X I)^[n] (s,false)) = 2 * macroStateBits.size (T.retireRun X I n s) + 1 + 1 := by
    rw [prodBitEncoding_size, e1, boolBitEncoding_size]
  rw [hL]
  show _ ≤ (2 * (1000 * 101 ^ 2 * (Λs + 11)) + 2) *
    ((prodBitEncoding runStB (listBitEncoding VB)).size ((s,false),s.1.2.2) + 1) ^ 3
  calc 2 * macroStateBits.size (T.retireRun X I n s) + 1 + 1
      ≤ 2 * (1000 * 101 ^ 2 * (Λs + 11) * (S + 1) ^ 3) + 2 * (S + 1) ^ 3 := by omega
    _ = (2 * (1000 * 101 ^ 2 * (Λs + 11)) + 2) * (S + 1) ^ 3 := by ring
    _ ≤ (2 * (1000 * 101 ^ 2 * (Λs + 11)) + 2) *
          ((prodBitEncoding runStB (listBitEncoding VB)).size ((s,false),s.1.2.2) + 1) ^ 3 :=
        Nat.mul_le_mul_left _ hcube

/-- **The retirement program computes the retirement** (for Lemma 14.13) of a state that writes the live
map with at most one nesting entry per port: the vacua chosen by the ray tables of the two shores, every state of the
run within the cap. -/
theorem retireRunP_retireAll {X : T.FoldedExtraction} (ι : K →+* ℂ) (hι : ∀ a, ι (star a) = star (ι a))
    (I : ∀ b, T.IslandCompletion X b) (cand : ∀ b, T.IslandCandidates X b (I b)) (cubes : T.OldWordCubes)
    (apart : ∀ l ∈ T.decoders true, l ∉ T.decoders false) {entrance : MacroState} {M : LiveMap} (col : M.Coloured)
    {Act : Bool → Set (GramMsg T.q K)} (F : ∀ b, T.RayFamily b (Act b)) (typeWord : Bool → ℕ → Word)
    (offType : ∀ b, ∀ dec ∈ T.decoders b, ∀ Z : Word, Z ≠ typeWord b dec → T.decoderRay b dec Z = none)
    {hostIn : ℕ → ℕ} {legs : ℕ → List ℕ} {detached : List (List ℕ)} {s : MacroState}
    {physical old : List MacroVertex} (shape : Shape T entrance M s hostIn legs detached physical old)
    (nested : s.nesting.length ≤ (portList s.1.2.2).length) :
    (retireRunProgram (ofTable T) (retireTabsOf T X I) (fun b => (F b).rayTabs I (typeWord b)) (T.retireCap X)).run s =
      T.retireAll X I s :=
  retireRunP_run T X I _ _ s (fun n _ _ => retireRunProgram_step ι hι I cand cubes apart col F typeWord offType shape n)
    (fun n _ => retireRunP_fits ι hι I cand cubes apart col shape nested n)

/-- **The retirement of the design computes the retirement of the program and keeps the ledger.** -/
theorem retireProgram_run {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ} {X : T.FoldedExtraction}
    (ι : K →+* ℂ) (hι : ∀ a, ι (star a) = star (ι a)) (I : ∀ b, T.IslandCompletion X b)
    (cand : ∀ b, T.IslandCandidates X b (I b)) (cubes : T.OldWordCubes)
    (apart : ∀ l ∈ T.decoders true, l ∉ T.decoders false) {entrance : MacroState} {M : LiveMap} (col : M.Coloured)
    {Act : Bool → Set (GramMsg T.q K)} (F : ∀ b, T.RayFamily b (Act b)) (typeWord : Bool → ℕ → Word)
    (offType : ∀ b, ∀ dec ∈ T.decoders b, ∀ Z : Word, Z ≠ typeWord b dec → T.decoderRay b dec Z = none)
    (ds : DirectState MacroState G k) (step : FieldedCheckerboardStep) {hostIn : ℕ → ℕ} {legs : ℕ → List ℕ}
    {detached : List (List ℕ)} {physical old : List MacroVertex}
    (shape : Shape T entrance M ds.1 hostIn legs detached physical old)
    (nested : ds.1.nesting.length ≤ (portList ds.1.1.2.2).length) :
    (retireProgram (G := G) (k := k) (ofTable T) (retireTabsOf T X I) (fun b => (F b).rayTabs I (typeWord b))
      (T.retireCap X)).run (ds,step) = (T.retireAll X I ds.1,ds.2) := by
  simp only [retireProgram, Program.fanout_run, Program.comp_run, projectFirst_run, projectSecond_run]
  rw [retireRunP_retireAll ι hι I cand cubes apart col F typeWord offType shape nested]

end CoreProg

end SymPlGH.Record.Direct
