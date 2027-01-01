module

public import SymPlGH.Evaluation.Odd.Record.PostfixLabelsProgram
public import SymPlGH.Evaluation.Odd.Record.Tree.TreeStepTests
public import SymPlGH.Evaluation.Odd.Record.BlockIndexRecipe
public import SymPlGH.Complexity.Structured.ExactFiniteTagLookup
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Paper.Section15TwistTable

/-!
# The labels of an expression moved, as a program (Section 15, the form at every cut)

A map `φ` of the slot labels and maps `ψ a` of the reader slots of the letters move the labels of
an expression (`Expr.Labels.mapL`). One polynomial-time program reads, from the token word and the
codes of the labels of an expression, the codes of its moved labels (`relabelProgram`,
`relabelProgram_run`): it reads the labels of every token in postfix order, moves the labels of each
token by a fixed finite table (the slot label by `φ`, the reader slot of a reader of the letter `a`
by `ψ a`), gathers them back in prefix order and joins them.

For the slot moves this is `movedLabelsProgram`: a program printing a function of the moved input
from the codes of the labels of the input is obtained by composition with it.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Complexity SymPlGH.Complexity.Structured

local notation "NB" => natBitEncoding
local notation "NL" => listBitEncoding natBitEncoding
local notation "NLL" => listBitEncoding (listBitEncoding natBitEncoding)
local notation "TKB" => prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)
local notation "TLB" => prodBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))
  (listBitEncoding natBitEncoding)
local notation "AB" => prodBitEncoding (listBitEncoding natBitEncoding) (listBitEncoding natBitEncoding)

namespace Relabel

variable {n : ℕ} {G : Type} {readers : Fin n → ℕ} {d : ℕ}

/-- The moved code of a slot label: the code of the image under `φ` of the label it codes. -/
def codeMove (code : G ↪ Fin d) (φ : G → G) (c : Fin d) : ℕ :=
  match Expr.decodePerm code c with
  | some y => (code (φ y)).val
  | none => c.val

theorem codeMove_code (code : G ↪ Fin d) (φ : G → G) (g : G) : codeMove code φ (code g) = (code (φ g)).val := by
  unfold codeMove
  rw [Expr.decodePerm_code]

/-- **The table of moved labels of a token**: a token other than a reader with the code `c` of its
slot label is keyed by `([], [c])`; a reader of the letter `a` with codes `c` and `s` by
`([a], [c, s])`. -/
def table (code : G ↪ Fin d) (φ : G → G) (ψ : ∀ a, Fin (readers a) → Fin (readers a)) :
    List ((List ℕ × List ℕ) × List ℕ) :=
  (List.finRange d).map (fun c => (([], [c.val]), [codeMove code φ c])) ++
    (List.finRange n).flatMap fun a => (List.finRange d).flatMap fun c =>
      (List.finRange (readers a)).map fun s => (([a.val], [c.val, s.val]), [codeMove code φ c, (ψ a s).val])

/-- The key of a token with its labels. -/
def keyOf (it : ExprToken × List ℕ) : List ℕ × List ℕ :=
  (if it.1.1 = 2 then it.1.2 else [], it.2)

/-- The moved labels of a token: the entry of the table at its key. -/
def node (code : G ↪ Fin d) (φ : G → G) (ψ : ∀ a, Fin (readers a) → Fin (readers a))
    (it : ExprToken × List ℕ) : List ℕ :=
  ((table code φ ψ)[((table code φ ψ).map Prod.fst).idxOf (keyOf it)]?.getD (([], []), [])).2

theorem lookup_eq {K V : Type} [BEq K] [LawfulBEq K] (tags : List (K × V)) (dflt : K × V) (k : K) (v : V)
    (hmem : k ∈ tags.map Prod.fst) (hv : ∀ t ∈ tags, t.1 = k → t.2 = v) :
    (tags[(tags.map Prod.fst).idxOf k]?.getD dflt).2 = v := by
  have hlt : (tags.map Prod.fst).idxOf k < tags.length := by
    have := List.idxOf_lt_length_of_mem hmem
    simpa using this
  rw [List.getElem?_eq_getElem hlt, Option.getD_some]
  refine hv _ (List.getElem_mem hlt) ?_
  have h := List.getElem_idxOf (List.idxOf_lt_length_of_mem hmem)
  rw [List.getElem_map] at h
  exact h

theorem node_slot (code : G ↪ Fin d) (φ : G → G) (ψ : ∀ a, Fin (readers a) → Fin (readers a))
    (t : ExprToken) (ht : t.1 ≠ 2) (g : G) :
    node code φ ψ (t, [(code g).val]) = [(code (φ g)).val] := by
  unfold node
  have hk : keyOf (t, [(code g).val]) = ([], [(code g).val]) := by simp [keyOf, ht]
  rw [hk]
  refine lookup_eq _ _ _ _ ?_ ?_
  · simp only [table, List.map_append, List.mem_append]
    left
    exact List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨code g, List.mem_finRange _, rfl⟩, rfl⟩
  · intro tg htg hk'
    simp only [table, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_finRange, true_and] at htg
    rcases htg with ⟨c, rfl⟩ | ⟨a, c, s, rfl⟩
    · simp only [Prod.mk.injEq, List.cons.injEq, and_true, true_and] at hk'
      have hc : c = code g := Fin.ext hk'
      subst hc
      exact congrArg (fun x => [x]) (codeMove_code code φ g)
    · simp at hk'

theorem node_read (code : G ↪ Fin d) (φ : G → G) (ψ : ∀ a, Fin (readers a) → Fin (readers a))
    (a : Fin n) (g : G) (i : Fin (readers a)) :
    node code φ ψ ((2, [a.val]), [(code g).val, i.val]) = [(code (φ g)).val, (ψ a i).val] := by
  unfold node
  have hk : keyOf ((2, [a.val]), [(code g).val, i.val]) = ([a.val], [(code g).val, i.val]) := by simp [keyOf]
  rw [hk]
  refine lookup_eq _ _ _ _ ?_ ?_
  · simp only [table, List.map_append, List.mem_append]
    right
    refine List.mem_map.mpr ⟨_, List.mem_flatMap.mpr ⟨a, List.mem_finRange _,
      List.mem_flatMap.mpr ⟨code g, List.mem_finRange _, List.mem_map.mpr ⟨i, List.mem_finRange _, rfl⟩⟩⟩, rfl⟩
  · intro tg htg hk'
    simp only [table, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_finRange, true_and] at htg
    rcases htg with ⟨c, rfl⟩ | ⟨a', c, s, rfl⟩
    · simp at hk'
    · simp only [Prod.mk.injEq, List.cons.injEq, and_true] at hk'
      obtain ⟨ha, hc, hs⟩ := hk'
      have ha' : a' = a := Fin.ext ha
      subst ha'
      have hc' : c = code g := Fin.ext hc
      have hs' : s = i := Fin.ext hs
      subst hc' hs'
      show [codeMove code φ (code g), (ψ a' s).val] = _
      rw [codeMove_code]

/-! ### The moved labels token by token -/

variable {S : CouponSignature n}

/-- **The labels of the tokens of a moved expression are the moved labels of its tokens**, in
postfix order. -/
theorem zip_postLabels (code : G ↪ Fin d) (hr : ∀ a, readers a ≤ d) (φ : G → G)
    (ψ : ∀ a, Fin (readers a) → Fin (readers a)) :
    ∀ {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels G readers e),
      (e.tokens.zip (Expr.postLabels code hr e ℓ)).map (node code φ ψ) =
        Expr.postLabels code hr e (Expr.Labels.mapL φ ψ e ℓ)
  | _, _, .coupon _, g => by
    simp only [Expr.tokens, Expr.postLabels, Expr.Labels.mapL, List.zip_cons_cons, List.zip_nil_right,
      List.map_cons, List.map_nil]
    rw [node_slot code φ ψ _ (by simp) g]
  | _, _, .id _, g => by
    simp only [Expr.tokens, Expr.postLabels, Expr.Labels.mapL, List.zip_cons_cons, List.zip_nil_right,
      List.map_cons, List.map_nil]
    rw [node_slot code φ ψ _ (by simp) g]
  | _, _, .read a, ℓ => by
    simp only [Expr.tokens, Expr.postLabels, Expr.Labels.mapL, List.zip_cons_cons, List.zip_nil_right,
      List.map_cons, List.map_nil]
    exact congrArg (fun x => [x]) (node_read code φ ψ a ℓ.1 ℓ.2)
  | _, _, .comp f g, ℓ => by
    have hf := (Expr.prefix_align code hr f ℓ.2.1 0).2.2.1
    have hg := (Expr.prefix_align code hr g ℓ.2.2 0).2.2.1
    simp only [Expr.tokens, Expr.postLabels, Expr.Labels.mapL]
    rw [List.zip_append (by simp [hf, hg]), List.zip_append hf.symm, List.map_append, List.map_append,
      zip_postLabels code hr φ ψ f, zip_postLabels code hr φ ψ g]
    simp only [List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil]
    rw [node_slot code φ ψ _ (by simp) ℓ.1]
  | _, _, .tensor f g, ℓ => by
    have hf := (Expr.prefix_align code hr f ℓ.2.1 0).2.2.1
    have hg := (Expr.prefix_align code hr g ℓ.2.2 0).2.2.1
    simp only [Expr.tokens, Expr.postLabels, Expr.Labels.mapL]
    rw [List.zip_append (by simp [hf, hg]), List.zip_append hf.symm, List.map_append, List.map_append,
      zip_postLabels code hr φ ψ f, zip_postLabels code hr φ ψ g]
    simp only [List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil]
    rw [node_slot code φ ψ _ (by simp) ℓ.1]

/-- **The prefix labels are the postfix labels read at the postfix index of every node in prefix
order.** -/
theorem prefixLabels_eq_gather (code : G ↪ Fin d) (hr : ∀ a, readers a ≤ d) {u v : List (Fin n)}
    (e : Expr S u v) (ℓ : Expr.Labels G readers e) :
    Expr.prefixLabels code hr e ℓ = (e.prefixIdx 0).map fun i => (Expr.postLabels code hr e ℓ).getD i [] := by
  obtain ⟨h1, h2, -, -, h5⟩ := Expr.prefix_align code hr e ℓ 0
  apply List.ext_getElem (by simp [h1, h2])
  intro k hk hk'
  rw [List.getElem_map]
  obtain ⟨-, -, h53, -⟩ := h5 k (by rw [h1, ← h2]; exact hk)
  rw [Nat.sub_zero, List.getElem?_eq_getElem hk] at h53
  rw [List.getD_eq_getElem?_getD, h53]
  rfl

/-! ### The program -/

/-- The moved labels of a token, as a program. -/
def nodeProgram (code : G ↪ Fin d) (φ : G → G) (ψ : ∀ a, Fin (readers a) → Fin (readers a)) :
    Program (ExprToken × List ℕ) (List ℕ) TLB NL := by
  let tag : Program (ExprToken × List ℕ) ℕ TLB NB := (projectFirst NB NL).comp (projectFirst TKB NL)
  let ws : Program (ExprToken × List ℕ) (List ℕ) TLB NL := (projectSecond NB NL).comp (projectFirst TKB NL)
  let isRead := equal.comp (tag.fanout (constant TLB NB 2))
  let key : Program (ExprToken × List ℕ) (List ℕ × List ℕ) TLB AB :=
    ((selectByBool NL).comp (isRead.fanout (ws.fanout (constant TLB NL [])))).fanout (projectSecond TKB NL)
  exact ((projectSecond AB NL).comp
    ((exactFiniteTagLookupProgram AB (prodBitEncoding AB NL) (table code φ ψ) Prod.fst (([], []), [])).comp
      key)).transport (node code φ ψ) (by
        rintro ⟨⟨tg, w⟩, labs⟩
        simp (config := { zetaDelta := true }) only [Program.comp_run, Program.fanout_run, projectFirst_run,
          projectSecond_run, constant_run, equal_run, selectByBool_run, exactFiniteTagLookupProgram_run]
        unfold node keyOf
        by_cases h : tg = 2 <;> simp [h])

@[simp] theorem nodeProgram_run (code : G ↪ Fin d) (φ : G → G) (ψ : ∀ a, Fin (readers a) → Fin (readers a))
    (it : ExprToken × List ℕ) : (nodeProgram code φ ψ).run it = node code φ ψ it := rfl

/-- **The codes of the moved labels, from the token word and the codes of the labels.** -/
def relabelProgram (code : G ↪ Fin d) (b₀ : Fin d) (φ : G → G) (ψ : ∀ a, Fin (readers a) → Fin (readers a)) :
    Program (List ExprToken × List (Fin d)) (List ExprToken × List (Fin d))
      (prodBitEncoding tokensBits (listBitEncoding (finBitEncoding d)))
      (prodBitEncoding tokensBits (listBitEncoding (finBitEncoding d))) := by
  let I := prodBitEncoding tokensBits (listBitEncoding (finBitEncoding d))
  let toks : Program (List ExprToken × List (Fin d)) (List ExprToken) I tokensBits :=
    projectFirst tokensBits (listBitEncoding (finBitEncoding d))
  let items := labelledTokensProgram.comp (PairFin.tokensLabelsProgram d)
  let post := (mapFramedList (nodeProgram code φ ψ)).comp items
  let P := PostfixProgram.prefixOrderProgram.comp toks
  let gathered := (mapFramedList (selectFramedListGetD NL [])).comp
    ((attachRetainedToFramedList NB NLL).comp (P.fanout post))
  let flat := (flattenFramedList NB).comp gathered
  exact toks.fanout ((mapFramedList (blockOfNatProgram b₀)).comp flat)

theorem items_run (ts : List ExprToken) (z : List (Fin d)) :
    (labelledTokensProgram.comp (PairFin.tokensLabelsProgram d)).run (ts, z) =
      ts.zip (PostfixProgram.postLabelsProgram.run (ts, z.map Fin.val)) := by
  show labelledTokensProgram.run ((PairFin.tokensLabelsProgram d).run (ts, z)) = _
  rw [PairFin.tokensLabelsProgram_run]
  rfl

theorem prefixOrder_run (ts : List ExprToken) (z : List (Fin d)) :
    (PostfixProgram.prefixOrderProgram.comp (projectFirst tokensBits (listBitEncoding (finBitEncoding d)))).run
      (ts, z) = PostfixProgram.prefixOrderProgram.run ts := rfl

/-- **The program prints the codes of the moved labels.** -/
theorem relabelProgram_run (code : G ↪ Fin d) (hr : ∀ a, readers a ≤ d) (b₀ : Fin d) (φ : G → G)
    (ψ : ∀ a, Fin (readers a) → Fin (readers a)) {u v : List (Fin n)} (e : Expr S u v)
    (ℓ : Expr.Labels G readers e) :
    (relabelProgram code b₀ φ ψ).run (e.tokens, Expr.encode code hr e ℓ) =
      (e.tokens, Expr.encode code hr e (Expr.Labels.mapL φ ψ e ℓ)) := by
  simp (config := { zetaDelta := true }) only [relabelProgram, Program.comp_run, Program.fanout_run,
    projectFirst_run, mapFramedList_run, attachRetainedToFramedList_run, flattenFramedList_run, List.map_map]
  rw [items_run, prefixOrder_run, PostfixProgram.prefixOrderProgram_tokens,
    PostfixProgram.postLabelsProgram_run code hr e ℓ]
  refine Prod.ext rfl ?_
  have hpost : List.map ((nodeProgram code φ ψ).run) (e.tokens.zip (Expr.postLabels code hr e ℓ)) =
      Expr.postLabels code hr e (Expr.Labels.mapL φ ψ e ℓ) := zip_postLabels code hr φ ψ e ℓ
  rw [hpost]
  have hg : List.map ((selectFramedListGetD NL []).run ∘ fun entry =>
      (entry, Expr.postLabels code hr e (Expr.Labels.mapL φ ψ e ℓ))) (e.prefixIdx 0) =
      Expr.prefixLabels code hr e (Expr.Labels.mapL φ ψ e ℓ) := by
    rw [prefixLabels_eq_gather code hr e]
    refine List.map_congr_left fun i _ => ?_
    simp [selectFramedListGetD_run, List.getD_eq_getElem?_getD]
  simp only [Function.comp_def] at hg ⊢
  rw [hg, ← Expr.encode_eq_flatten, List.map_map]
  conv_rhs => rw [← List.map_id (Expr.encode code hr e (Expr.Labels.mapL φ ψ e ℓ))]
  refine List.map_congr_left fun c _ => ?_
  exact blockOfNatProgram_run b₀ c.val c.isLt

end Relabel

open VerificationInput (movedLabels)

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L}

/-- **The codes of the labels moved by a slot permutation `g`**, as a program (`Relabel.relabelProgram`
with the conjugation by `g` and the action of `g` on the reader slots). -/
def movedLabelsProgram {d : ℕ} (code : R.Perms ↪ Fin d) (g : R.Perms) :
    Program (List ExprToken × List (Fin d)) (List ExprToken × List (Fin d))
      (prodBitEncoding tokensBits (listBitEncoding (finBitEncoding d)))
      (prodBitEncoding tokensBits (listBitEncoding (finBitEncoding d))) :=
  Relabel.relabelProgram code (code 1) (fun h => g * h * g⁻¹) (VerificationInput.slotMove g)

/-- **The program prints the codes of the labels moved by `g`.** -/
theorem movedLabelsProgram_run {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d) (g : R.Perms)
    {u v : List (Fin R.letters)} (e : Expr R.signature u v) (ℓ : Expr.Labels R.Perms R.readerCount e) :
    (movedLabelsProgram code g).run (e.tokens, Expr.encode code hr e ℓ) =
      (e.tokens, Expr.encode code hr e (movedLabels g e ℓ)) :=
  Relabel.relabelProgram_run code hr (code 1) _ _ e ℓ

/-- **The codes of the labels of a moved input**: at codes `z` of the labels of a shaped input, the
program prints codes of the labels of the input moved by `g`, which decode to them. -/
theorem movedLabelsProgram_input {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d) (g : R.Perms)
    (x : ShapedInput R) (z : Fin (Expr.arity x.expr) → Fin d)
    (hz : Expr.decode code x.expr (List.ofFn z) = some (x.labels, [])) :
    ∃ z' : Fin (Expr.arity (x.moved g).expr) → Fin d,
      (movedLabelsProgram code g).run (x.expr.tokens, List.ofFn z) = ((x.moved g).expr.tokens, List.ofFn z') ∧
        Expr.decode code (x.moved g).expr (List.ofFn z') = some ((x.moved g).labels, []) := by
  have henc : List.ofFn z = Expr.encode code hr x.expr x.labels := by
    simpa using Expr.eq_encode_of_decode code hr x.expr (List.ofFn z) x.labels [] hz
  have hlab : (x.moved g).labels = movedLabels g x.expr x.labels := rfl
  let l := Expr.encode code hr x.expr (movedLabels g x.expr x.labels)
  have hl : l.length = Expr.arity x.expr := Expr.length_encode code hr _ _
  have hz' : List.ofFn (fun i : Fin (Expr.arity x.expr) => l[i.val]'(hl.symm ▸ i.isLt)) = l :=
    List.ext_getElem (by simp [hl]) fun k h1 h2 => by simp
  refine ⟨fun i => l[i.val]'(hl.symm ▸ i.isLt), ?_, ?_⟩
  · rw [henc, movedLabelsProgram_run code hr g x.expr x.labels]
    exact Prod.ext rfl hz'.symm
  · show Expr.decode code x.expr (List.ofFn fun i : Fin (Expr.arity x.expr) => l[i.val]'(hl.symm ▸ i.isLt)) = _
    rw [hz', hlab]
    have h := Expr.decode_encode code hr x.expr (movedLabels g x.expr x.labels) []
    rw [List.append_nil] at h
    exact h

end SymPlGH.Evaluation.Odd.Record
