module

public import SymPlGH.Decision.Compile.Bal.EncTok

/-!
# Listed diagrams on tokens

Lemma 43.1 (each diagram of the list is a finite expression in the listed
maps, identities, composition, tensor and adjoint) and Lemma 43.2, read on data. The postfix tokens of a
diagram are read by two stacks, one of words and one of diagrams (`tstep`). Any algebra of the
diagram expressions (`TAlg`) over a catamorphism of words is read by the same stack fold with values
in place of words and diagrams (`TAlg.foldl_step`, `TAlg.decA_eq`). The symbolic value of a diagram
(`Shape.stv`) is such a catamorphism with words carried as their normalized tokens and code lists
(`cata_stv`), so the symbolic listed values (`slvalsT_eq`), the symbolic listed terms (`shtermsT_eq`)
and the listed memberships (`lmemT_eq`) are read from token lists.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal

open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Compile

/-- **An algebra of the diagram expressions** over values `α` of words. -/
structure TAlg (α β : Type) where
  /-- Identities. -/
  idT : α → β
  /-- Composites, the first map first. -/
  compT : β → β → β
  /-- Tensor products. -/
  tensT : β → β → β
  /-- Adjoints. -/
  adjT : β → β
  /-- Associators. -/
  assocT : α → α → α → β
  /-- Inverse associators. -/
  assocIT : α → α → α → β
  /-- Left unitors. -/
  luT : α → β
  /-- Inverse left unitors. -/
  luIT : α → β
  /-- Right unitors. -/
  ruT : α → β
  /-- Inverse right unitors. -/
  ruIT : α → β
  /-- Listed generators. -/
  genT : ℕ → β

namespace TAlg

variable {α β : Type} (A : TAlg α β)

/-- The catamorphism of a diagram expression, words read by `fW`. -/
def cata (fW : Word ℕ → α) : UTm → β
  | .id W => A.idT (fW W)
  | .comp f g => A.compT (cata fW f) (cata fW g)
  | .tensor f g => A.tensT (cata fW f) (cata fW g)
  | .adj f => A.adjT (cata fW f)
  | .assoc U V W => A.assocT (fW U) (fW V) (fW W)
  | .assocI U V W => A.assocIT (fW U) (fW V) (fW W)
  | .lu U => A.luT (fW U)
  | .luI U => A.luIT (fW U)
  | .ru U => A.ruT (fW U)
  | .ruI U => A.ruIT (fW U)
  | .gen k => A.genT k

variable (e : α) (lf : ℕ → α) (nd : α → α → α)

/-- The operation `o` of an odd token on the stacks of values. -/
def ostep : ℕ → List α → List β → Option (List α × List β)
  | 0, W :: ws, ts => some (ws, A.idT W :: ts)
  | 1, ws, g :: f :: ts => some (ws, A.compT f g :: ts)
  | 2, ws, g :: f :: ts => some (ws, A.tensT f g :: ts)
  | 3, ws, f :: ts => some (ws, A.adjT f :: ts)
  | 4, W :: V :: U :: ws, ts => some (ws, A.assocT U V W :: ts)
  | 5, W :: V :: U :: ws, ts => some (ws, A.assocIT U V W :: ts)
  | 6, U :: ws, ts => some (ws, A.luT U :: ts)
  | 7, U :: ws, ts => some (ws, A.luIT U :: ts)
  | 8, U :: ws, ts => some (ws, A.ruT U :: ts)
  | 9, U :: ws, ts => some (ws, A.ruIT U :: ts)
  | o + 10, ws, ts => some (ws, A.genT o :: ts)
  | _, _, _ => none

/-- One step of the stack fold of the algebra over postfix diagram tokens. -/
def step : Option (List α × List β) → ℕ → Option (List α × List β)
  | some (ws, ts), t =>
    if t % 2 = 0 then (Prog.astep e lf nd (some ws) (t / 2)).map fun ws' => (ws', ts)
    else A.ostep ((t - 1) / 2) ws ts
  | none, _ => none

/-- The token step of the listing program on encoded words is the encoding of the word step. -/
theorem astep_map : ∀ (ws : List (Word ℕ)) (n : ℕ),
    Prog.astep e lf nd (some (ws.map (Prog.wcata e lf nd))) n =
      (wstep (some ws) n).map (List.map (Prog.wcata e lf nd))
  | _, 0 => rfl
  | [], 1 => rfl
  | [_], 1 => rfl
  | _ :: _ :: _, 1 => rfl
  | _, _ + 2 => rfl

/-- One step of the fold of the algebra is the image of one step of `tstep`. -/
theorem step_map (ws : List (Word ℕ)) (ts : List UTm) (t : ℕ) :
    A.step e lf nd (some (ws.map (Prog.wcata e lf nd), ts.map (A.cata (Prog.wcata e lf nd)))) t =
      (tstep (some (ws, ts)) t).map fun p =>
        (p.1.map (Prog.wcata e lf nd), p.2.map (A.cata (Prog.wcata e lf nd))) := by
  by_cases h : t % 2 = 0
  · simp only [step, tstep, h, ↓reduceIte, astep_map]
    rcases wstep (some ws) (t / 2) with _ | ws' <;> rfl
  · simp only [step, tstep, h, ↓reduceIte]
    unfold ostep
    generalize (t - 1) / 2 = o
    rcases o with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | o <;>
      rcases ws with _ | ⟨W, _ | ⟨V, _ | ⟨U, ws⟩⟩⟩ <;> rcases ts with _ | ⟨g, _ | ⟨f, ts⟩⟩ <;> rfl

/-- The listing step started from failure stays failed. -/
theorem foldl_step_none : ∀ l : List ℕ, l.foldl (A.step e lf nd) none = none
  | [] => rfl
  | _ :: l => foldl_step_none l

/-- Folding the token step over any list from `none` gives `none`. -/
theorem foldl_tstep_none : ∀ l : List ℕ, l.foldl tstep none = none
  | [] => rfl
  | _ :: l => foldl_tstep_none l

/-- **The stack fold of the algebra is the image of the stack fold of `tstep`.** -/
theorem foldl_step : ∀ (l : List ℕ) (ws : List (Word ℕ)) (ts : List UTm),
    l.foldl (A.step e lf nd) (some (ws.map (Prog.wcata e lf nd), ts.map (A.cata (Prog.wcata e lf nd)))) =
      (l.foldl tstep (some (ws, ts))).map fun p =>
        (p.1.map (Prog.wcata e lf nd), p.2.map (A.cata (Prog.wcata e lf nd)))
  | [], _, _ => rfl
  | t :: l, ws, ts => by
    rw [List.foldl_cons, List.foldl_cons, step_map]
    rcases tstep (some (ws, ts)) t with _ | ⟨ws', ts'⟩
    · rw [Option.map_none, foldl_step_none, foldl_tstep_none]; rfl
    · exact foldl_step l ws' ts'

/-- The value read from a token list: the single value left on empty word stack. -/
def decA (l : List ℕ) : Option β :=
  match l.foldl (A.step e lf nd) (some ([], [])) with
  | some ([], [b]) => some b
  | _ => none

/-- **The value read from the tokens of a diagram is its catamorphism.** -/
theorem decA_eq (l : List ℕ) : A.decA e lf nd l = (decT l).map (A.cata (Prog.wcata e lf nd)) := by
  have h := A.foldl_step e lf nd l [] []
  rw [List.map_nil, List.map_nil] at h
  unfold decA decT
  rw [h]
  rcases l.foldl tstep (some ([], [])) with _ | ⟨ws, ts⟩
  · rfl
  · rcases ws with _ | ⟨w, ws⟩ <;> rcases ts with _ | ⟨x, _ | ⟨y, ts⟩⟩ <;> rfl

end TAlg

/-- A word fold into pairs is the pair of the two word folds. -/
theorem wcata_pair {α β : Type} (e₁ : α) (l₁ : ℕ → α) (n₁ : α → α → α) (e₂ : β) (l₂ : ℕ → β)
    (n₂ : β → β → β) : ∀ W : Word ℕ,
    Prog.wcata (e₁, e₂) (fun c => (l₁ c, l₂ c)) (fun a b => (n₁ a.1 b.1, n₂ a.2 b.2)) W =
      (Prog.wcata e₁ l₁ n₁ W, Prog.wcata e₂ l₂ n₂ W)
  | .empty => rfl
  | .letter _ => rfl
  | .tensor U V => by
    show (_, _) = _
    rw [wcata_pair e₁ l₁ n₁ e₂ l₂ n₂ U, wcata_pair e₁ l₁ n₁ e₂ l₂ n₂ V]; rfl

/-- Words on data: normalized tokens and code list. -/
abbrev EW := List ℕ × List ℕ

/-- The product of two words on data. -/
def tensW (a b : EW) : EW := (a.1 ++ b.1 ++ [1], a.2 ++ b.2)

/-- The empty word on data. -/
def eW : EW := ([0], [0])

namespace Shape

variable (s : Shape) (Ms : ℕ → SM)

/-- The leaf of the word algebra on data. -/
def wtokL (c : ℕ) : EW := (if c < s.nsym then [c + 2] else [0], Prog.slLeaf s c)

/-- The word on data of a word in letter numbers. -/
def wtok (W : Word ℕ) : EW := Prog.wcata eW s.wtokL tensW W

/-- The token of a word is the encoding of its numbered symmetric word with its code list. -/
theorem wtok_eq (W : Word ℕ) : s.wtok W = (encW (wN (s.wS W)), s.sl (s.wS W)) := by
  have h := wcata_pair [0] (fun c => if c < s.nsym then [c + 2] else [0]) (fun a b => a ++ b ++ [1])
    [0] (Prog.slLeaf s) (· ++ ·) W
  rw [wtok, show eW = ([0], [0]) from rfl, show s.wtokL = fun c => ((if c < s.nsym then [c + 2] else [0]),
    Prog.slLeaf s c) from rfl, show tensW = fun a b => (a.1 ++ b.1 ++ [1], a.2 ++ b.2) from rfl, h]
  exact Prod.ext (Prog.encW_wN_wdec s W).symm (Prog.sl_wdec s W).symm

/-- The data of a symbolic value: words as normalized tokens with their code lists. -/
def encE (r : Word s.Sym × Word s.Sym × SM) : EW × EW × SM :=
  ((encW (wN r.1), s.sl r.1), (encW (wN r.2.1), s.sl r.2.1), r.2.2)

/-- **The algebra of symbolic values on data.** -/
def stvAlg : TAlg EW (Option (EW × EW × SM)) where
  idT w := some (w, w, s.sP Ms w.2)
  compT F G := match F, G with
    | some (U, V, F), some (V', W, G) => if V.1 = V'.1 then some (U, W, s.scomp U.2 V.2 W.2 G F) else none
    | _, _ => none
  tensT F G := match F, G with
    | some (U, V, F), some (U', V', G) => some (tensW U U', tensW V V', s.stens Ms U.2 V.2 U'.2 V'.2 F G)
    | _, _ => none
  adjT F := F.map fun r => (r.2.1, r.1, s.sadj r.1.2 r.2.1.2 r.2.2)
  assocT U V W := some (tensW (tensW U V) W, tensW U (tensW V W), s.sA Ms U.2 V.2 W.2)
  assocIT U V W := some (tensW U (tensW V W), tensW (tensW U V) W, s.sAI Ms U.2 V.2 W.2)
  luT U := some (tensW eW U, U, s.slu Ms U.2)
  luIT U := some (U, tensW eW U, s.sluI Ms U.2)
  ruT U := some (tensW U eW, U, s.sru Ms U.2)
  ruIT U := some (U, tensW U eW, s.sruI Ms U.2)
  genT k := if k < s.allSym.length then
    some ((Prog.nrm s (s.gen k).1, s.sl (s.canonS (s.gen k).1)),
      (Prog.nrm s (s.gen k).2.1, s.sl (s.canonS (s.gen k).2.1)), Ms (s.gen k).2.2) else none

/-- Two symmetric words have the same code exactly when they are equal. -/
theorem encW_wN_inj {U V : Word s.Sym} : encW (wN U) = encW (wN V) ↔ U = V := by
  constructor
  · intro h
    have := congrArg s.canonS h
    rwa [s.canonS_encW, s.canonS_encW] at this
  · rintro rfl; rfl

/-- **The symbolic value of a diagram is the catamorphism of the algebra on data.** -/
theorem cata_stv : ∀ t : UTm, (s.stvAlg Ms).cata s.wtok t = (s.stv Ms t).map s.encE
  | .id W => by simp only [TAlg.cata, stv, wtok_eq, Option.map_some]; rfl
  | .comp f g => by
    rw [TAlg.cata, cata_stv f, cata_stv g, stv]
    rcases s.stv Ms f with _ | ⟨U, V, F⟩ <;> rcases s.stv Ms g with _ | ⟨V', W, G⟩
    · rfl
    · rfl
    · rfl
    · show (if encW (wN V) = encW (wN V') then _ else none) = Option.map _ (if V = V' then _ else none)
      by_cases h : V = V'
      · rw [ite_of (s.encW_wN_inj.2 h), ite_of h]; rfl
      · rw [ite_of_not (fun h' => h (s.encW_wN_inj.1 h')), ite_of_not h]; rfl
  | .tensor f g => by
    rw [TAlg.cata, cata_stv f, cata_stv g, stv]
    rcases s.stv Ms f with _ | ⟨U, V, F⟩ <;> rcases s.stv Ms g with _ | ⟨U', V', G⟩ <;> rfl
  | .adj f => by
    rw [TAlg.cata, cata_stv f, stv]
    rcases s.stv Ms f with _ | ⟨U, V, F⟩ <;> rfl
  | .assoc U V W => by simp only [TAlg.cata, stv, wtok_eq, Option.map_some]; rfl
  | .assocI U V W => by simp only [TAlg.cata, stv, wtok_eq, Option.map_some]; rfl
  | .lu U => by simp only [TAlg.cata, stv, wtok_eq, Option.map_some]; rfl
  | .luI U => by simp only [TAlg.cata, stv, wtok_eq, Option.map_some]; rfl
  | .ru U => by simp only [TAlg.cata, stv, wtok_eq, Option.map_some]; rfl
  | .ruI U => by simp only [TAlg.cata, stv, wtok_eq, Option.map_some]; rfl
  | .gen k => by
    show (if k < s.allSym.length then _ else none) = Option.map _ (if k < s.allSym.length then _ else none)
    by_cases hk : k < s.allSym.length
    · rw [ite_of hk, ite_of hk, Prog.nrm_eq, Prog.nrm_eq]; rfl
    · rw [ite_of_not hk, ite_of_not hk]; rfl

/-- The symbolic value read from the tokens of a diagram, on data. -/
def stvTok (t : List ℕ) : Option (EW × EW × SM) := ((s.stvAlg Ms).decA eW s.wtokL tensW t).bind id

/-- The token form of the symmetric terms at a code is the encoded symmetric terms of the decoded
    word. -/
theorem stvTok_eq (t : List ℕ) : s.stvTok Ms t = ((decT t).bind (s.stv Ms)).map s.encE := by
  rw [stvTok, TAlg.decA_eq]
  rcases decT t with _ | u
  · rfl
  · show (s.stvAlg Ms).cata s.wtok u = _
    rw [cata_stv]; rfl

/-- Two code lists have equal normal forms exactly when their canonical symmetric words are equal. -/
theorem nrm_inj {u v : List ℕ} : Prog.nrm s u = Prog.nrm s v ↔ s.canonS u = s.canonS v := by
  rw [Prog.nrm_eq, Prog.nrm_eq, s.encW_wN_inj]

/-- A symbolic value on data between the words with normalized tokens `nu`, `nv`. -/
def satT (nu nv : List ℕ) : Option (EW × EW × SM) → Option SM
  | some (U, V, F) => if U.1 = nu ∧ V.1 = nv then some F else none
  | none => none

/-- **The symbolic values of the diagrams listed for two token words.** -/
def slvalsT (u v : List ℕ) : List SM :=
  s.queries.flatMap fun e => if Prog.nrm s e.1 = Prog.nrm s u ∧ Prog.nrm s e.2.1 = Prog.nrm s v then
    e.2.2.filterMap fun t => satT (Prog.nrm s u) (Prog.nrm s v) (s.stvTok Ms t) else []

/-- The token satisfaction test agrees with the symbolic one at canonical words. -/
theorem satT_enc (u v : List ℕ) (o : Option (Word s.Sym × Word s.Sym × SM)) :
    satT (Prog.nrm s u) (Prog.nrm s v) (o.map s.encE) = s.satUV (s.canonS u) (s.canonS v) o := by
  rcases o with _ | ⟨U, V, F⟩
  · rfl
  · show (if encW (wN U) = Prog.nrm s u ∧ encW (wN V) = Prog.nrm s v then _ else none) =
      (if U = s.canonS u ∧ V = s.canonS v then _ else none)
    simp only [Prog.nrm_eq, s.encW_wN_inj]

/-- The token listed values are the symbolic listed values at canonical words. -/
theorem slvalsT_eq (u v : List ℕ) : s.slvalsT Ms u v = s.slvals Ms (s.canonS u) (s.canonS v) := by
  unfold slvalsT slvals
  refine List.flatMap_congr fun e _ => ?_
  by_cases h : s.canonS e.1 = s.canonS u ∧ s.canonS e.2.1 = s.canonS v
  · rw [ite_of ⟨s.nrm_inj.2 h.1, s.nrm_inj.2 h.2⟩, ite_of h]
    refine List.filterMap_congr rfl fun t _ => ?_
    rw [stvTok_eq, satT_enc]
  · rw [ite_of_not (fun h' => h ⟨s.nrm_inj.1 h'.1, s.nrm_inj.1 h'.2⟩), ite_of_not h]

/-- The canonical symmetric word of the code `[0]` is the empty word. -/
theorem canonS_zero : s.canonS [0] = .empty := rfl

/-- The canonical symmetric word of the unit joined with a normalized code `v` is the empty word
    tensored with the canonical word of `v`. -/
theorem canonS_unit (v : List ℕ) : s.canonS ([0] ++ Prog.nrm s v ++ [1]) = .tensor .empty (s.canonS v) := by
  rw [show [0] ++ Prog.nrm s v ++ [1] = Prog.nrm s [0] ++ Prog.nrm s v ++ [1] from rfl, Prog.canonS_cat]
  rfl

/-- Two optional remainders have the same code exactly when they are equal. -/
theorem ocode_inj {i j : Option s.Rem} : s.ocode i = s.ocode j ↔ i = j := by
  constructor
  · intro h
    rcases i with _ | ⟨i, hi⟩ <;> rcases j with _ | ⟨j, hj⟩
    · rfl
    · exact absurd h (by simp [ocode])
    · exact absurd h (by simp [ocode])
    · simp only [ocode, Nat.add_right_cancel_iff] at h
      subst h; rfl
  · rintro rfl; rfl

/-- **The symbolic listed terms of `H(iU, jV)` on data**: remainder codes and token words. -/
def shtermsT (ki kj : ℕ) (u v : List ℕ) : List SM :=
  (s.bmaps.flatMap fun b =>
    if b.1 = s.ocode (s.odec ki) ∧ b.2.1 = s.ocode (s.odec kj) then
      (s.slvalsT Ms u (Prog.nrm s b.2.2.1 ++ Prog.nrm s v ++ [1])).map fun Sg =>
        s.sterm Ms (s.rl (s.odec ki)) (s.sl (s.canonS u)) (s.sl (s.canonS b.2.2.1)) (s.sl (s.canonS v))
          (s.rl (s.odec kj)) (Ms b.2.2.2) Sg
    else []) ++
  (if s.ocode (s.odec ki) = s.ocode (s.odec kj) then
    (s.slvalsT Ms u ([0] ++ Prog.nrm s v ++ [1])).map fun Sg =>
      s.sterm Ms (s.rl (s.odec ki)) (s.sl (s.canonS u)) [0] (s.sl (s.canonS v)) (s.rl (s.odec kj))
        (s.sru Ms (s.rl (s.odec ki))) Sg
  else [])

/-- The token form of the terms of `H` at coded remainders and words is their formula form at the
    decoded remainders and words. -/
theorem shtermsT_eq (ki kj : ℕ) (u v : List ℕ) :
    s.shtermsT Ms ki kj u v = s.shterms Ms (s.odec ki) (s.odec kj) (s.canonS u) (s.canonS v) := by
  unfold shtermsT shterms sbterms srterms
  congr 1
  · refine List.flatMap_congr fun b _ => ?_
    by_cases h : b.1 = s.ocode (s.odec ki) ∧ b.2.1 = s.ocode (s.odec kj)
    · rw [ite_of h, ite_of h, slvalsT_eq, Prog.canonS_cat]
    · rw [ite_of_not h, ite_of_not h]
  · by_cases h : s.odec ki = s.odec kj
    · rw [ite_of (s.ocode_inj.2 h), ite_of h, slvalsT_eq, canonS_unit]
    · rw [ite_of_not (fun h' => h (s.ocode_inj.1 h')), ite_of_not h]

/-- **A listed membership on data.** -/
def lmemT (ki : ℕ) (u : List ℕ) (kj : ℕ) (v : List ℕ) (S : SM) : RealTest.RFormula :=
  s.memAt (s.rl (s.odec ki) ++ s.sl (s.canonS u)) (s.rl (s.odec kj) ++ s.sl (s.canonS v)) S
    (s.shtermsT Ms ki kj u v)

/-- The token form of the membership test at coded remainders and words is its formula form at the
    decoded remainders and words. -/
theorem lmemT_eq (ki : ℕ) (u : List ℕ) (kj : ℕ) (v : List ℕ) (S : SM) :
    s.lmemT Ms ki u kj v S = s.lmemF Ms (s.odec ki) (s.canonS u) (s.odec kj) (s.canonS v) S := by
  rw [lmemT, shtermsT_eq]; rfl

end Shape

end SymPlGH.Decision.Compile.Bal
