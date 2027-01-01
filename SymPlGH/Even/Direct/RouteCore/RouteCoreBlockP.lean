module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreLeafBlockP
public import SymPlGH.Evaluation.Odd.Record.Core.CoreSegAssembly
public import SymPlGH.Evaluation.Odd.Record.Core.CoreSegLabels
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeKeyedPL
public import SymPlGH.Even.Direct.RouteCore.RouteCoreEval

/-!
# The program of the block of an island core at the readings of the route

Lemmas 14.36 and 14.37 (the
local map of the closure is a fixed finite table at the label, the port words and the turn tuple of its table
entry), at the lifts of the letters (Section 14), and Lemma 14.36.

The block of an island core `Λ ; U` (`coreLeafBlock` at the triples `coreTriples` of its closure reading, its input
letter and the directions of its enlarged root) reads the fibres of the values of the two readings at `coreReadIdx`:
after a base and the fibres of the earlier readings, at the code of the value. The triples at the codes depend only
on a finite key: the label and the port words of the closure when its entries are listed (nothing otherwise), the
shape of the closure reading and the right lift of the core. So the block is the program `coreLeafBlockP` with the
triples of the fixed table `coreRawTab` at the key and the offsets of the readings:

* `descPos_eq_idxOf`, `descPosProgram`, `readOffProgram`: the place of the descriptor of a reading and the offset of its fibres,
  as programs;
* `coreLeafBlockP_run_reads`: **the program runs the block of the core at the fibres `coreReadIdx` of its readings**;
* `localKeyTL_table`, `coreLTL_table`: the table of the local maps of the closure at a value is the local key at the
  lifts of its table entry (Lemma 14.37);
* `coreLocKeyOf`, `coreLocTab`, `coreLocTab_keyOf`, `coreRawTab`, `coreRawKeys`, `coreRawTab_closure`: the finite key
  of a core and the table of the triples at the codes;
* `coreLocKeyPL`, `coreLocKeyPL_run`: the key of the closure read off the environment of the walk at the lifts, at the
  root token of the closure.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CToken ctokenBits CompressedExpansion OExpr WordProgram Word portWordAt)
open SymPlGH.Record.Direct.CompileProg (NB BB RB WInfo wIsB ifProgram ifProgram_run portBW windowsOf)
open SymPlGH.Record.Direct.CoreProg (takeP takeP_run)
open SymPlGH.Evaluation.Summation (FoldDefs foldDefsBits)
open EvenProg (SubAt rootAt addP addP_run)

/-! ## The places and the offsets of the readings as programs -/

section Reads

variable {I : Type} {eI : BitEncoding I}

/-- **The place of a descriptor is the first index of its pair of tokens** among the pairs of tokens of the
descriptors. -/
theorem descPos_eq_idxOf {Ξ : Type} (l : List (ℕ × ℕ × Ξ)) (tc t : ℕ) :
    descPos l tc t = (l.map fun d => (d.1, d.2.1)).idxOf (tc, t) := by
  unfold descPos
  induction l with
  | nil => rfl
  | cons d l ih =>
      rw [List.findIdx_cons, List.map_cons, List.idxOf_cons, ih]
      by_cases h : d.1 = tc ∧ d.2.1 = t
      · have hb : ((d.1, d.2.1) == (tc, t)) = true := by
          rw [beq_iff_eq, h.1, h.2]
        rw [hb]
        simp [h]
      · have hb : ((d.1, d.2.1) == (tc, t)) = false := by
          rw [beq_eq_false_iff_ne]
          intro he
          exact h ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩
        rw [hb]
        simp [h]

/-- **The place of the descriptor of a reading, as a program**: the first descriptor of the list read by `lProgram` with the
root token read by `tcP` and the token read by `tP`. -/
def descPosProgram {Ξ : Type} {eΞ : BitEncoding Ξ}
    (lProgram : Program I (List (ℕ × ℕ × Ξ)) eI (listBitEncoding (prodBitEncoding NB (prodBitEncoding NB eΞ))))
    (tcP tP : Program I ℕ eI NB) : Program I ℕ eI NB :=
  (firstIndexFramedList (prodBitEncoding NB NB)).comp ((tcP.fanout tP).fanout
    ((mapFramedList ((projectFirst _ _).fanout ((projectFirst _ _).comp (projectSecond _ _)))).comp lProgram))

theorem descPosProgram_run {Ξ : Type} {eΞ : BitEncoding Ξ}
    (lProgram : Program I (List (ℕ × ℕ × Ξ)) eI (listBitEncoding (prodBitEncoding NB (prodBitEncoding NB eΞ))))
    (tcP tP : Program I ℕ eI NB) (i : I) :
    (descPosProgram lProgram tcP tP).run i = descPos (lProgram.run i) (tcP.run i) (tP.run i) := by
  rw [descPos_eq_idxOf]
  simp only [descPosProgram, Program.comp_run, Program.fanout_run, firstIndexFramedList_run, mapFramedList_run]
  rfl

/-- **The offset of the fibres of a reading, as a program**: the base read by `BaseP` and the number of the values of
the readings read by `rdsProgram` before the place read by `posProgram`. -/
def readOffProgram {r : ℕ} (BaseP : Program I ℕ eI NB) (rdsProgram : Program I (List (ℕ × List (Fin r))) eI (readingsBits r))
    (posProgram : Program I ℕ eI NB) : Program I ℕ eI NB :=
  addP BaseP (valueCountProgram (takeP posProgram rdsProgram))

theorem readOffProgram_run {r : ℕ} (BaseP : Program I ℕ eI NB)
    (rdsProgram : Program I (List (ℕ × List (Fin r))) eI (readingsBits r)) (posProgram : Program I ℕ eI NB) (i : I) :
    (readOffProgram BaseP rdsProgram posProgram).run i = BaseP.run i + valueCount ((rdsProgram.run i).take (posProgram.run i)) := by
  simp only [readOffProgram, addP_run, valueCountProgram_run, takeP_run]

end Reads

/-! ## The block of a core at the fibres of its readings -/

section AtReads

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (P : ProbeTables M hsize Λ val)
  {T : EvenTables M hsize Λ val} (Rd : ReadTables P T) {n : ℕ} (readers : Fin n → ℕ) (d : ℕ)
  {I : Type} {eI : BitEncoding I} {r₀ : ℕ} (nC : ℕ) {K : Type} [DecidableEq K] (eK : BitEncoding K)

/-- **The program runs the block of an island core at the fibres of its readings** (Lemma 14.36):
at the closure reading at the token `tcl` and the input letter at the root token `pc` (the readings of shapes `ξ`
placed by `posR` after the base `base` among the readings `rdsK`), when the table at the key of the input holds the
triples at the codes of the values, the offset programs read the offsets of the two readings and `βP` reads `βU`, the
program runs `coreLeafBlock` at the triples whose fibres are at `coreReadIdx`. -/
theorem coreLeafBlockP_run_reads {r Kmax Omax : ℕ} (keyP : Program I K eI eK) (keys : List K)
    (raw : K → Fin M.blocks → List (ℕ × ℕ × Fin (coreDirN P))) (b₁P b₂P βP : Program I ℕ eI NB) (i : I)
    (hk : keyP.run i ∈ keys) (base : ℕ) (rdsK : List (ℕ × List (Fin r))) (posR : ℕ → ℕ)
    (ξ : ℕ → CoreShape Kmax Omax) (tcl pc : ℕ) (clT : CoreValue readers d → P.LEntry)
    (tyL : (Σ a : Fin n, Fin (readers a)) → Σ a : Fin R.letters, Fin (R.readerCount a))
    (hraw : ∀ col, raw (keyP.run i) col = coreTriples P Rd (shapeValues readers d (ξ tcl))
      (valueCode readers d (ξ tcl)) clT (readerSlotList readers)
      (fun s => valueCode readers d (ξ pc) (coreInValue s)) tyL col)
    (hb₁ : b₁P.run i = base + valueCount (rdsK.take (posR tcl)))
    (hb₂ : b₂P.run i = base + valueCount (rdsK.take (posR pc))) (βU : ℕ) (hβ : βP.run i = βU) :
    (coreLeafBlockP (r₀ := r₀) M.blocks (coreDirN P) nC (coreTriplesTabProgram M.blocks (coreDirN P) eK keyP keys raw) b₁P
        b₂P βP).run i =
      coreLeafBlock (r₀ := r₀) M.blocks (coreDirN P) nC
        (coreTriples P Rd (shapeValues readers d (ξ tcl)) (coreReadIdx readers d base rdsK posR ξ tcl) clT
          (readerSlotList readers) (fun s => coreReadIdx readers d base rdsK posR ξ pc (coreInValue s)) tyL) βU :=
  coreLeafBlockP_run_eq nC eK P Rd keyP keys raw b₁P b₂P βP i hk _ _ clT _ _ tyL hraw _ _ βU hb₁ hb₂ hβ

end AtReads

/-! ## The table of the local maps of the closure at its values -/

section Closure

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {readers : Fin n → ℕ}
  {d : ℕ} (code : R.Perms ↪ Fin d) (hrL : ∀ a, readers a ≤ d) (ws : WordProgram) (wp : CExpr S → List ℕ)
  (P : ProbeTables M hsize Λ val) (X : CompressedExpansion S) (wt : Λ → ℕ)
  (Cons : H → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels R.Perms readers e → Prop) (lift : Fin n → H)
  (ty : List (Fin n) → H → List (Fin R.letters))
  (lmatL : H → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels R.Perms readers e → R.Perms → H → M.LMat)

/-- **The entry of a table coupon at the lifts at a turn tuple is the local key at the lifts of its table entry**
(Lemma 14.37), when the word coordinates of the table entries are their reader slots. -/
theorem localKeyTL_table
    (hwp : ∀ l s t e, X.table l (portWordAt ws s) (portWordAt ws t) = some e → wp (.table l s t) = readSlots e)
    (l : ℕ) (s t : ℕ × Bool) (τ : List (Fin d)) (ρ : H) (h : R.Perms) (s' : H) :
    localKeyTL code hrL ws wp P X wt Cons lift ty lmatL (.table l s t) [] τ ρ h s' =
      localKeyL code hrL P X wt Cons lift ty lmatL l (portWordAt ws s) (portWordAt ws t) τ ρ h s' := by
  unfold localKeyTL localKeyL
  congr 1
  funext x
  apply propext
  constructor
  · intro H e he ℓ hc hw
    refine H ⟨_, _, e⟩ [] (by simp [CExpr.expandVars, he]) ℓ hc List.Forall₂.nil ?_
    simpa [wordCoords, hwp l s t e he] using hw
  · intro H E ps hE ℓ hc _ hw
    simp only [CExpr.expandVars, Option.map_eq_some_iff] at hE
    obtain ⟨e, he, hEe⟩ := hE
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEe
    exact H e he ℓ hc (by simpa [wordCoords, hwp l s t e he] using hw)

/-- **The table of the local maps of a closure at a value is the local key at the lifts of its table entry** at the
turn tuple of the value (Lemma 14.37; the closure has no variables), at the twist `1` read back from its code. -/
theorem coreLTL_table
    (hwp : ∀ l s t e, X.table l (portWordAt ws s) (portWordAt ws t) = some e → wp (.table l s t) = readSlots e)
    (l : ℕ) (s t : ℕ × Bool) (off : ℕ) (ρ : H) (τ : List (Fin d)) (sw : List (Σ a : Fin n, Fin (readers a))) :
    coreLTL code hrL ws wp P X wt Cons lift ty lmatL (coreTwistOf code) (.table l s t) off ρ 1 (τ, (code 1 : ℕ), sw) =
      localKeyL code hrL P X wt Cons lift ty lmatL l (portWordAt ws s) (portWordAt ws t) τ ρ 1 1 := by
  have h0 : nVars (CExpr.table (S := S) l s t) = 0 := by simp [nVars, CExpr.varKinds]
  rw [coreLTL, h0, List.take_zero, List.drop_zero, coreTwistOf_code, localKeyTL_table code hrL ws wp P X wt Cons lift
    ty lmatL hwp]

variable (KLE : List (ℕ × Word × Word))

/-- **The key of a closure**: its label and port words when they are listed, nothing otherwise. -/
def coreLocKeyOf (l : ℕ) (u v : Word) : Option (ℕ × Word × Word) :=
  if (l, u, v) ∈ KLE then some (l, u, v) else none

/-- **The table of the local maps of a closure at a key**: the local key at the lifts at a listed key at the turn
tuple of the value, the right lift `ρ` and the label and twist `1`; the entry of least weight otherwise. -/
def coreLocTab (k : Option (ℕ × Word × Word)) (ρ : H) (a : CoreValue readers d) : P.LEntry :=
  match k with
  | some k => localKeyL code hrL P X wt Cons lift ty lmatL k.1 k.2.1 k.2.2 a.1 ρ 1 1
  | none => localNone P wt

/-- **The table at the key of a closure is the local key at the lifts of its table entry**, when every listed entry
of its label is in the list of keys. -/
theorem coreLocTab_keyOf {l : ℕ} {u v : Word} (hKLE : ∀ e, X.table l u v = some e → (l, u, v) ∈ KLE) (ρ : H)
    (a : CoreValue readers d) :
    coreLocTab code hrL P X wt Cons lift ty lmatL (coreLocKeyOf KLE l u v) ρ a =
      localKeyL code hrL P X wt Cons lift ty lmatL l u v a.1 ρ 1 1 := by
  unfold coreLocKeyOf
  by_cases hm : (l, u, v) ∈ KLE
  · simp only [hm, ↓reduceIte]
    rfl
  · simp only [hm, ↓reduceIte]
    have hX : X.table l u v = none := by
      rcases hx : X.table l u v with _ | e
      · rfl
      · exact absurd (hKLE e hx) hm
    exact (localKeyL_none hX a.1 ρ 1 1).symm

variable {T : EvenTables M hsize Λ val} (Rd : ReadTables P T) {Kmax Omax : ℕ}
  (tyLOf : H → (Σ a : Fin n, Fin (readers a)) → Σ a : Fin R.letters, Fin (R.readerCount a))

/-- **The triples of a core at the codes at a key** (Lemma 14.36): at the key of its closure, the shape of its
closure reading and its right lift, the triples of the values of the shape, the input letters and the directions of
the root at the table of the local maps of the closure at the key. -/
def coreRawTab (key : Option (ℕ × Word × Word) × CoreShape Kmax Omax × H) (col : Fin M.blocks) :
    List (ℕ × ℕ × Fin (coreDirN P)) :=
  coreTriples P Rd (shapeValues readers d key.2.1) (valueCode readers d key.2.1)
    (coreLocTab code hrL P X wt Cons lift ty lmatL key.1 key.2.2) (readerSlotList readers)
    (fun s => valueCode readers d (CoreShape.inLetter (Kmax := Kmax) (Omax := Omax)) (coreInValue s))
    (tyLOf key.2.2) col

variable [Fintype H]

/-- **The keys of the table of the triples**: the listed keys of the closures and none, every shape and every right
lift. -/
def coreRawKeys : List (Option (ℕ × Word × Word) × CoreShape Kmax Omax × H) :=
  (none :: KLE.map some).flatMap fun k => (Finset.univ : Finset (CoreShape Kmax Omax)).toList.flatMap fun ξ =>
    (Finset.univ : Finset H).toList.map fun ρ => (k, ξ, ρ)

theorem coreLocKeyOf_mem (l : ℕ) (u v : Word) : coreLocKeyOf KLE l u v ∈ none :: KLE.map some := by
  unfold coreLocKeyOf
  split_ifs with h
  · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, h, rfl⟩)
  · exact List.mem_cons_self

omit [Group H] in
theorem mem_coreRawKeys {k : Option (ℕ × Word × Word)} (hk : k ∈ none :: KLE.map some) (ξ : CoreShape Kmax Omax)
    (ρ : H) : (k, ξ, ρ) ∈ coreRawKeys KLE := by
  simp only [coreRawKeys, List.mem_flatMap, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and]
  exact ⟨k, hk, ξ, ρ, rfl⟩

omit [Fintype H] in
/-- **The table of the triples at the key of a closure holds the triples of the core** (Lemmas 14.36 and 14.37): at
the label and the port words of a closure `.table l s t` whose listed entries are in the list of keys, the shape `ξ`
of its reading and the right lift `ρ`, the triples at the codes of the values at the table of the local maps
`coreLTL` of the closure at the values, the twist `1` and the right lift `ρ`. -/
theorem coreRawTab_closure
    (hwp : ∀ l s t e, X.table l (portWordAt ws s) (portWordAt ws t) = some e → wp (.table l s t) = readSlots e)
    {l : ℕ} {s t : ℕ × Bool}
    (hKLE : ∀ e, X.table l (portWordAt ws s) (portWordAt ws t) = some e → (l, portWordAt ws s, portWordAt ws t) ∈ KLE)
    (ξ : CoreShape Kmax Omax) (ρ : H) (off : ℕ) (col : Fin M.blocks) :
    coreRawTab code hrL P X wt Cons lift ty lmatL Rd tyLOf
        (coreLocKeyOf KLE l (portWordAt ws s) (portWordAt ws t), ξ, ρ) col =
      coreTriples P Rd (shapeValues readers d ξ) (valueCode readers d ξ)
        (fun a => coreLTL code hrL ws wp P X wt Cons lift ty lmatL (coreTwistOf code) (.table l s t) off ρ 1
          (a.1, (code 1 : ℕ), []))
        (readerSlotList readers)
        (fun s => valueCode readers d (CoreShape.inLetter (Kmax := Kmax) (Omax := Omax)) (coreInValue s)) (tyLOf ρ)
        col := by
  unfold coreRawTab
  congr 1
  funext a
  rw [coreLocTab_keyOf code hrL P X wt Cons lift ty lmatL KLE hKLE ρ a,
    coreLTL_table code hrL ws wp P X wt Cons lift ty lmatL hwp l s t off ρ a.1 []]

end Closure

namespace EvenProg

/-! ## The key of the closure read off the environment of the walk at the lifts -/

section LocKey

open SymPlGH.Record.Direct.CompileProg (portBW_eq)

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  (Tb : EvenTables M hsize Λ val) (LB : LedgerOps Λ) (Gl : List ℕ) (R₀ : RecordDatum L) (H : Type)
  [Group H] [Fintype H] [DecidableEq H] (d : ℕ) (KLE : List (ℕ × Word × Word)) (KW : ℕ)
  (uW : Program (WEnvL Tb Gl R₀ H d) (List WInfo) (wenvLBits Tb LB Gl R₀ H d) wIsB)

/-- The encoding of the key of a closure. -/
abbrev locOptKeyBits : BitEncoding (Option (ℕ × Word × Word)) :=
  optionBitEncoding (prodBitEncoding NB (prodBitEncoding RB RB))

/-- **The key of the closure at the frame, as a program**: at short port words the label and the port words of the
token of the frame when they are listed, nothing otherwise. -/
def coreLocKeyPL : Program (LInL Tb Gl R₀ H d) (Option (ℕ × Word × Word)) (linLBits Tb LB Gl R₀ H d) locOptKeyBits :=
  (ifProgram (andTP (wSome Tb LB Gl (portP Tb LB Gl KW false)) (wSome Tb LB Gl (portP Tb LB Gl KW true)))
      ((fixedFiniteValueTableProgram (prodBitEncoding NB (prodBitEncoding RB RB)) locOptKeyBits KLE some none).comp
        ((tNum Tb LB Gl d (tokP Tb LB Gl d)).fanout ((wGet Tb LB Gl (portP Tb LB Gl KW false)).fanout
          (wGet Tb LB Gl (portP Tb LB Gl KW true)))))
      (constant _ locOptKeyBits none)).comp (adaptLP Tb LB Gl R₀ H d uW)

omit [Group H] in
/-- **The program reads the key of the closure** (Lemma 14.37): on an environment at the lifts of an expression whose
windows `uW` agree at the ports of a table coupon with the windows of the short port words of at most `KW` letters of
the untyped word program, at a frame at the root token of the coupon, when the listed keys have port words of at most
`KW` letters. -/
theorem coreLocKeyPL_run {c : CExpr R₀.signature} {P₀ : SymPlGH.Record.Direct.DecoProgram}
    {x : LInL Tb Gl R₀ H d} (htoks : x.1.1.1.1 = c.tokens) {l : ℕ} {s t : ℕ × Bool} {q v : ℕ}
    (hs : SubAt c 0 0 (CExpr.table (S := R₀.signature) l s t) q v)
    (hroot : x.2.2.1 = rootAt q (CExpr.table (S := R₀.signature) l s t))
    (hag : PortsAgree KW (uW.run x.1) (windowsOf KW (SymPlGH.Record.Direct.eraseDecorated P₀)) (2, l, s, t))
    (hKLEK : ∀ k ∈ KLE, k.2.1.length ≤ KW ∧ k.2.2.length ≤ KW) :
    (coreLocKeyPL Tb LB Gl R₀ H d KLE KW uW).run x =
      coreLocKeyOf KLE l (portWordAt (SymPlGH.Record.Direct.eraseDecorated P₀) s)
        (portWordAt (SymPlGH.Record.Direct.eraseDecorated P₀) t) := by
  have htok : tokAt x.1.1.1.1 x.2.2.1 = (2, l, s, t) := by
    rw [htoks, hroot, tokAt_root_eq hs]
    rfl
  have hps : portBW KW (uW.run x.1) s =
      portBW KW (windowsOf KW (SymPlGH.Record.Direct.eraseDecorated P₀)) s :=
    (hag (by norm_num) (by norm_num)).1
  have hpt : portBW KW (uW.run x.1) t =
      portBW KW (windowsOf KW (SymPlGH.Record.Direct.eraseDecorated P₀)) t :=
    (hag (by norm_num) (by norm_num)).2 rfl
  simp only [coreLocKeyPL, Program.comp_run, ifProgram_run, andTP_run, wSome_run, portP_run, adaptLP_run, adaptEnv,
    Bool.false_eq_true, ↓reduceIte, htok, hps, hpt, portBW_eq]
  by_cases hshort : (portWordAt (SymPlGH.Record.Direct.eraseDecorated P₀) s).length ≤ KW ∧
      (portWordAt (SymPlGH.Record.Direct.eraseDecorated P₀) t).length ≤ KW
  · obtain ⟨hu, hv⟩ := hshort
    simp only [hu, hv, ↓reduceIte, Option.isSome_some, Bool.and_self, Program.fanout_run, tNum_run, tokP_run,
      wGet_run, portP_run, Bool.false_eq_true, htok, hps, hpt, portBW_eq, Option.getD_some]
    unfold coreLocKeyOf
    by_cases hm : (l, portWordAt (SymPlGH.Record.Direct.eraseDecorated P₀) s,
        portWordAt (SymPlGH.Record.Direct.eraseDecorated P₀) t) ∈ KLE
    · simp only [hm, ↓reduceIte]
      exact fixedFiniteValueTableProgram_mem _ _ _ _ _ _ hm
    · simp only [hm, ↓reduceIte]
      exact table_run_of_not_mem _ _ _ _ _ _ hm
  · have hn : coreLocKeyOf KLE l (portWordAt (SymPlGH.Record.Direct.eraseDecorated P₀) s)
        (portWordAt (SymPlGH.Record.Direct.eraseDecorated P₀) t) = none := by
      unfold coreLocKeyOf
      have hm : (l, portWordAt (SymPlGH.Record.Direct.eraseDecorated P₀) s,
          portWordAt (SymPlGH.Record.Direct.eraseDecorated P₀) t) ∉ KLE := fun hm => hshort (hKLEK _ hm)
      simp only [hm, ↓reduceIte]
    rw [hn]
    by_cases hu : (portWordAt (SymPlGH.Record.Direct.eraseDecorated P₀) s).length ≤ KW <;>
      by_cases hv : (portWordAt (SymPlGH.Record.Direct.eraseDecorated P₀) t).length ≤ KW <;>
      simp_all

end LocKey

end EvenProg

end SymPlGH.Evaluation.Odd.Record
