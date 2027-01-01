module

public import SymPlGH.Paper.Section14PlusHidKeysT
public import SymPlGH.Paper.Section14RecordPlusDecoRunLegsD

/-!
# The keys of a local tensor with its legs, as a program (Lemma 14.36)

The keys of the legs of a word (`legKeysAt`) at legs with at most one variable are the keys `.leg i j o 0` at the legs
with a variable (`legKeysAt_eq`); the legs of `D⁺` carry at most one variable, at an output read forwards or a start
(`hidVarCount_stdLegS`). As programs: the tokens of the keys of the legs of a word (`legKeysP`), of a local tensor
with its legs (`occKeysP`), and whether a leg of `D⁺` carries a variable (`legVarP`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (TB RB PB ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run
  natProgram natProgram_run enumProgram enumProgram_run flatMapWithProgram flatMapWithProgram_run lengthProgram
  lengthProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (appP appP_run singleProgram singleProgram_run addP addP_run orBP orBP_run)

/-! ## The keys of the legs of a word -/

section Spec

variable {P : PlusData} (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)

theorem mapIdx_eq_map_pairs {α β : Type} (f : ℕ → α → β) (W : List α) :
    W.mapIdx f = (W.mapIdx fun k a => (k, a)).map fun p => f p.1 p.2 := by
  apply List.ext_getElem
  · simp
  · intro n h1 h2
    simp

/-- **The keys of the legs of a word at legs with at most one variable**: the key `.leg i j o 0` at every leg `o`
with a variable. -/
theorem legKeysAt_eq (i j : ℕ) (h1 : ∀ o a, plusVarCount (leg i j o a) ≤ 1) : ∀ (off : ℕ) (W : Word),
    legKeysAt leg i j off W = (W.mapIdx fun k a => (k, a)).flatMap fun p =>
      if plusVarCount (leg i j (off + p.1) p.2) = 1 then [PlusVarKey.leg i j (off + p.1) 0] else []
  | _, [] => rfl
  | off, a :: W => by
      rw [legKeysAt, legKeysAt_eq i j h1 (off + 1) W, List.mapIdx_cons, List.flatMap_cons,
        mapIdx_eq_map_pairs (fun k a => (k + 1, a)) W, List.flatMap_map]
      congr 1
      · have := h1 off a
        rcases Nat.lt_or_ge (plusVarCount (leg i j off a)) 1 with h | h
        · have h0 : plusVarCount (leg i j off a) = 0 := by omega
          simp [h0]
        · have h0 : plusVarCount (leg i j off a) = 1 := by omega
          simp [h0]
      · apply List.flatMap_congr
        intro p _
        simp only [Nat.add_assoc, Nat.add_comm 1]

end Spec

variable {P : PlusData} (Cat : PlusCatalogue P)

/-- **A leg of `D⁺` carries at most one variable**, one exactly at an output read forwards or a start. -/
theorem hidVarCount_stdLegS (ws : WordProgram) (sel starts : ℕ → ℕ → ℕ → Bool) (i j o : ℕ) (a : Letter) :
    plusVarCount (Cat.stdLegS ws sel starts i j o a) = if (sel i j o || starts i j o) = true then 1 else 0 := by
  unfold PlusCatalogue.stdLegS PlusCatalogue.stdLeg
  cases sel i j o <;> cases starts i j o <;> simp [plusVarCount]

/-! ## The programs -/

section Programs

variable {Y : Type} {eY : BitEncoding Y}

/-- The token of a key from its five fields. -/
def hidKeyTokP (tag iP jP oP : Program Y ℕ eY NB) (b₁ b₂ : Program Y Bool eY BB) : Program Y CToken eY ctokenBits :=
  tag.fanout (iP.fanout ((jP.fanout b₁).fanout (oP.fanout b₂)))

@[simp] theorem hidKeyTokP_run (tag iP jP oP : Program Y ℕ eY NB) (b₁ b₂ : Program Y Bool eY BB) (y : Y) :
    (hidKeyTokP tag iP jP oP b₁ b₂).run y = (tag.run y, iP.run y, (jP.run y, b₁.run y), (oP.run y, b₂.run y)) := by
  simp [hidKeyTokP]

/-- The context of the legs of a word. -/
abbrev LegZ (Y : Type) := (ℕ × Letter) × Y

variable (iP jP offP : Program Y ℕ eY NB) (W : Program Y Word eY (listBitEncoding PB))
  (vP : Program ((ℕ × Letter) × Y) Bool (prodBitEncoding (prodBitEncoding NB PB) eY) BB)

/-- The position of a leg in the context of the legs of a word. -/
abbrev legOZ : Program ((ℕ × Letter) × Y) ℕ (prodBitEncoding (prodBitEncoding NB PB) eY) NB :=
  addP (inProgram offP) ((projectFirst NB PB).comp (entProgram _))

/-- **The tokens of the keys of the legs of a word** from the leg `offP`: the token of `.leg i j o 0` at every leg
where `vP` holds. -/
def legKeysP : Program Y (List CToken) eY TB :=
  flatMapWithProgram (enumProgram W)
    (ifProgram (vP.comp (((legOZ offP).fanout ((projectSecond NB PB).comp (entProgram _))).fanout
        (projectSecond _ eY))) (singleProgram (hidKeyTokP (constant _ NB 1) (inProgram iP) (inProgram jP) (legOZ offP)
      (constant _ BB false) (constant _ BB false))) (constant _ TB []))

theorem legKeysP_run {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} (y : Y)
    (hv : ∀ o a, vP.run ((o, a), y) = decide (plusVarCount (leg (iP.run y) (jP.run y) o a) = 1))
    (h1 : ∀ o a, plusVarCount (leg (iP.run y) (jP.run y) o a) ≤ 1) :
    (legKeysP iP jP offP W vP).run y =
      (legKeysAt leg (iP.run y) (jP.run y) (offP.run y) (W.run y)).map keyTok := by
  rw [legKeysAt_eq leg _ _ h1, List.map_flatMap]
  unfold legKeysP
  rw [flatMapWithProgram_run, enumProgram_run]
  apply List.flatMap_congr
  intro p _
  rw [ifProgram_run]
  simp only [Program.comp_run, Program.fanout_run, addP_run, inProgram_run, projectFirst_run, projectSecond_run,
    entProgram_run, hv]
  by_cases h : plusVarCount (leg (iP.run y) (jP.run y) (offP.run y + p.1) p.2) = 1
  · simp [h, keyTok]
  · simp [h, constant_run]

/-- **The tokens of the keys of a local tensor with its legs** (`occKeys`), the words `U` and `V`. -/
def occKeysP (U V : Program Y Word eY (listBitEncoding PB))
    (vP : Program ((ℕ × Letter) × Y) Bool (prodBitEncoding (prodBitEncoding NB PB) eY) BB) : Program Y (List CToken) eY TB :=
  appP (legKeysP iP jP (constant _ NB 0) U vP)
    (consP (hidKeyTokP (constant _ NB 0) iP jP (constant _ NB 0) (constant _ BB false) (constant _ BB false))
      (legKeysP iP jP (lengthProgram U) V vP))

theorem occKeysP_run {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} (U V : Program Y Word eY (listBitEncoding PB))
    (y : Y) (hv : ∀ o a, vP.run ((o, a), y) = decide (plusVarCount (leg (iP.run y) (jP.run y) o a) = 1))
    (h1 : ∀ o a, plusVarCount (leg (iP.run y) (jP.run y) o a) ≤ 1) :
    (occKeysP iP jP U V vP).run y = (occKeys leg (iP.run y) (jP.run y) (U.run y) (V.run y)).map keyTok := by
  unfold occKeysP occKeys
  rw [appP_run, consP_run, legKeysP_run _ _ _ _ _ y (fun o a => by rw [hv]) h1,
    legKeysP_run _ _ _ _ _ y (fun o a => by rw [hv]) h1]
  simp [keyTok, lengthProgram_run, constant_run]

end Programs

/-! ## The legs of `D⁺` with a variable -/

section LegVar

variable (K : RecordKit) (CP : Cat.Programs) (KP : K.PlusPrograms) (b : ℕ)

/-- **Whether a leg of `D⁺` carries a variable**, as a program: an output read forwards or a start. -/
def legVarP : Program ((ℕ × (ℕ × (ℕ × Letter))) × Record) Bool LegCtxB BB :=
  orBP (fwdOutP lgR lgI lgJ lgO CP.fixed CP.wl b (lgWords Cat K CP KP))
    (legStartP Cat lgR lgI lgJ lgO CP.fixed CP.wl b (lgWords Cat K CP KP))

/-- **The program tells the legs of `D⁺` with a variable**, at every record whose fixed tensors have at most `b`
letters. -/
theorem legVarP_run (r : Record) (i j o : ℕ) (a : Letter)
    (hb : ∀ e ∈ r.exprs, match e with
      | .fixed _ s g => (legWord r.program s).length + (legWord r.program g).length ≤ b
      | .fixedMap _ s g => (legWord r.program s).length + (legWord r.program g).length ≤ b
      | _ => True) :
    (legVarP Cat K CP KP b).run ((i, (j, (o, a))), r) =
      decide (plusVarCount (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r) i j o a) = 1) := by
  have hdet : ∀ t w, r.exprs.getD i (.cup 0) = .detached t w →
      (lgWords Cat K CP KP).run ((i, (j, (o, a))), r) = Record.legWords Cat K r i j :=
    fun t w hn => detWordsP_run Cat K lgR lgI lgJ KP.detSrc CP.side CP.wl CP.readoutWire ((i, (j, (o, a))), r)
      KP.detSrc_run CP.side_run CP.wl_run CP.readoutWire_run t w hn
  have hF := fwdOutP_run Cat K lgR lgI lgJ lgO CP.fixed CP.wl b (lgWords Cat K CP KP) ((i, (j, (o, a))), r)
    CP.fixed_run CP.wl_run hb hdet
  have hS := legStartP_run Cat K lgR lgI lgJ lgO CP.fixed CP.wl b (lgWords Cat K CP KP) ((i, (j, (o, a))), r)
    CP.fixed_run CP.wl_run hb hdet
  simp only [lgR, lgI, lgJ, lgO, projectFirst_run, projectSecond_run, Program.comp_run] at hF hS
  rw [legVarP, orBP_run, hF, hS, hidVarCount_stdLegS]
  cases Record.fwdOut Cat K r i j o <;> cases Record.runStarts Cat K r i j o <;> simp

end LegVar

end SymPlGH.Paper.Section14Record
