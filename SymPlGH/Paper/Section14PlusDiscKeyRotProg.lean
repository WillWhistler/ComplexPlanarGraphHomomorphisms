module

public import SymPlGH.Paper.Section14PlusDiscKeyNodeLits
public import SymPlGH.Paper.Section14PlusDiscFamilyMcompStep

/-!
# The keys of a map of a rotated form and the choice of a composite, as programs (Lemma 14.36)

* `rotLitP`, `rokP`: the fixed tokens of the keys of the map of a rotated form in the disc with the seams (the seams at
  the counters `3`, `0` of the right side and `2`, `1` of the left side) and the presence of its data, read off the data
  of the disc (`rotDataInP`); they meet the keys (`rotLitP_run`, `rokP_run`);
* `mcompCondP`: the choice of a composite of two nodes, read off the tokens of their symbolic parts (`mcompCondP_run`);
  where the symbolic parts spell the parts, it is the choice of the keys (`mcompCond_iff`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Record.Direct SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Section14Composite
  SymPlGH.NativeOwner
open SymPlGH.Record.Direct.CompileProg (TB RB PB ifProgram ifProgram_run andP andP_run notP notP_run windowsProgram
  windowsProgram_run)
open SymPlGH.Record.Direct.CoreProg (entProgram entProgram_run inProgram inProgram_run natProgram natProgram_run
  enumProgram enumProgram_run flatMapWithProgram flatMapWithProgram_run lengthProgram lengthProgram_run wordLens
  wordLensProgram wordLensProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (appP appP_run singleProgram singleProgram_run isNatProgram isNatProgram_run
  getDP getDP_run ltP ltP_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg renaming consP → econsP, consP_run → econsP_run

/-! ## The seams -/

/-- The counters of the adjoint and of the inclusion at a seam: `3`, `0` for the right side, `2`, `1` for the left
side. -/
abbrev seamA : Bool → ℕ → ℕ := fun s _ => if s then 3 else 2
abbrev seamI : Bool → ℕ → ℕ := fun s _ => if s then 0 else 1

/-- The tokens of the keys of the seam of the side `s` at the segment `m`. -/
def seamToks (i : ℕ) (s : Bool) (m : ℕ) : List CToken := (seamKeys i s m (seamA s m) (seamI s m)).map keyTok

theorem flatMap_filter_ne_zero {β : Type} (g : ℕ → List β) : ∀ l : List ℕ,
    (l.filter (· ≠ 0)).flatMap g = l.flatMap fun m => if m = 0 then [] else g m
  | [] => rfl
  | m :: l => by
      rw [List.filter_cons, List.flatMap_cons, ← flatMap_filter_ne_zero g l]
      by_cases h : m = 0 <;> simp [h]

theorem range_eq_mapIdx_fst {α : Type} (ps : List α) :
    List.range ps.length = (ps.mapIdx fun k p => (k, p)).map Prod.fst := by
  apply List.ext_getElem <;> simp

/-- **The seams in their order, letter by letter of the ports of the wraps.** -/
theorem seamOrder_toks {α : Type} (i : ℕ) (ps : List α) (hasR hasL : Bool) :
    (seamOrder ps.length hasR hasL).flatMap (fun sm => (seamKeys i sm.1 sm.2 (seamA sm.1 sm.2)
        (seamI sm.1 sm.2)).map keyTok) =
      (ps.mapIdx fun k p => (k, p)).flatMap fun q => if q.1 = 0 then [] else
        (if hasL then seamToks i false q.1 else []) ++ (if hasR then seamToks i true q.1 else []) := by
  unfold seamOrder
  rw [flatMap_filter_ne_zero, range_eq_mapIdx_fst, List.flatMap_map, List.flatMap_assoc]
  apply List.flatMap_congr
  intro q _
  split_ifs <;> simp [seamToks]

/-! ## The programs -/

section Prog

variable {P : PlusData} {Cat : PlusCatalogue P} (CP : Cat.Programs) {K : RecordKit} (isWire : Program Letter Bool PB BB)
  (legP : Program ((ℕ × (ℕ × (ℕ × Letter))) × Record) (CExpr P.R.signature) LegCtxB compressBits)
  (legOf : Record → ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
  (hleg : ∀ r i j o a, legP.run ((i, (j, (o, a))), r) = legOf r i j o a)

/-- **The presence of the data of the map of a rotated form.** -/
def rokP : Program (SIn P) Bool (sinBits P) BB := (optionIsSome _).comp (rotDataInP CP isWire legP legOf hleg)

/-- The tokens of the keys of the inclusion of the side `s` at the counter `j`, with the number `np` of ports. -/
def rotInclP (s : Bool) (j : ℕ) (np : Program (SIn P) ℕ (sinBits P) NB) : Program (SIn P) (List CToken) (sinBits P) TB :=
  econsP (ifProgram (ltP (natProgram 0) np) (dkTokP 2 sxI (constant _ NB 0) s (constant _ NB 0) false)
      (dkTokP 4 sxI (constant _ NB j) true (constant _ NB 0) false))
    (singleProgram (dkTokP 4 sxI (constant _ NB j) false (constant _ NB 0) false))

/-- The tokens of the keys of the seam of the side `s` at the segment of an entry of the ports of the wraps. -/
def seamTokP (s : Bool) :
    Program ((ℕ × (ℕ × Bool)) × SIn P) (List CToken) (prodBitEncoding (prodBitEncoding NB PB) (sinBits P))
      TB :=
  let i := sxI.comp (projectSecond _ (sinBits P))
  let m := (projectFirst NB _).comp (entProgram (eI := sinBits P) _)
  econsP (dkTokP 4 i (constant _ NB (if s then 3 else 2)) false (constant _ NB 0) false)
    (econsP (dkTokP 2 i m s (constant _ NB 0) false)
      (singleProgram (dkTokP 4 i (constant _ NB (if s then 0 else 1)) false (constant _ NB 0) false)))

open Classical in
theorem rotDataInP_run (hW : ∀ a, isWire.run a = decide (∃ w, a = K.wire w)) (i tR tL j k : ℕ)
    (sl : List (TokParts P)) (c : SDiscCtx) :
    (rotDataInP CP isWire legP legOf hleg).run (((i, .rotMap tR tL j k), sl), c) =
      rotMapData Cat c.1.program (legOf c.1) K c.legs tR tL j k i := by
  rw [rotDataInP, rotDataP_run CP isWire legP legOf hleg _ _ _ _ _ _ _ _ _ _ hW _
    (by simp [windowsProgram_run]) (by simp [wordLensProgram_run])]
  exact rotMapDataE_eq (legOf c.1) CP K c.legs tR tL j k i

/-- **The fixed tokens of the keys of the map of a rotated form in the disc with the seams**, as a program. -/
def rotLitP : Program (SIn P) (List CToken) (sinBits P) TB :=
  let d := dataOr CP isWire legP legOf hleg
  let c1 := (projectFirst ItemsB ItemsB).comp ((projectSecond _ _).comp ((projectSecond _ _).comp d))
  let hasRP := (optionIsSome _).comp ((projectFirst _ _).comp d)
  let hasLP := (optionIsSome _).comp ((projectFirst _ _).comp ((projectSecond _ _).comp d))
  let np := lengthProgram (portsP CP sxWs c1)
  let seams := flatMapWithProgram (enumProgram (rotPortsP CP sxWs c1))
    (ifProgram (isNatProgram ((projectFirst NB PB).comp (entProgram (eI := sinBits P) _)) 0) (constant _ TB [])
      (appP (ifProgram (inProgram hasLP) (seamTokP false) (constant _ TB []))
        (ifProgram (inProgram hasRP) (seamTokP true) (constant _ TB []))))
  ifProgram (rokP CP isWire legP legOf hleg)
    (appP (appP (appP (appP (ifProgram hasRP (rotInclP true 0 np) (constant _ TB []))
        (ifProgram hasLP (rotInclP false 1 np) (constant _ TB []))) seams)
        (ifProgram hasLP (singleProgram (dkTokP 4 sxI (constant _ NB 2) false (constant _ NB 0) false))
          (constant _ TB [])))
      (ifProgram hasRP (singleProgram (dkTokP 4 sxI (constant _ NB 3) false (constant _ NB 0) false))
        (constant _ TB [])))
    (constant _ TB [])

open Classical in
theorem rokP_run (hW : ∀ a, isWire.run a = decide (∃ w, a = K.wire w)) (i tR tL j k : ℕ)
    (sl : List (TokParts P)) (c : SDiscCtx) :
    (rokP CP isWire legP legOf hleg).run (((i, .rotMap tR tL j k), sl), c) =
      (rotMapData Cat c.1.program (legOf c.1) K c.legs tR tL j k i).isSome := by
  simp [rokP, rotDataInP_run CP isWire legP legOf hleg hW]

open Classical in
/-- **The program prints the fixed tokens of the keys of the map of a rotated form**; none where its data is
missing. -/
theorem rotLitP_run (hW : ∀ a, isWire.run a = decide (∃ w, a = K.wire w)) (i tR tL j k : ℕ)
    (sl : List (TokParts P)) (c : SDiscCtx) :
    (rotLitP CP isWire legP legOf hleg).run (((i, .rotMap tR tL j k), sl), c) =
      match rotMapData Cat c.1.program (legOf c.1) K c.legs tR tL j k i with
      | some d => rotLitToks seamA seamI i (Cat.ports c.1.program d.2.2.1).length
          (rotPorts Cat c.1.program d.2.2.1).length d.1.isSome d.2.1.isSome
      | none => [] := by
  have hd := rotDataInP_run CP isWire legP legOf hleg hW i tR tL j k sl c
  unfold rotLitP
  rw [ifProgram_run, rokP_run CP isWire legP legOf hleg hW]
  rcases hr : rotMapData Cat c.1.program (legOf c.1) K c.legs tR tL j k i with _ | d
  · simp [constant_run]
  · simp only [Option.isSome_some, ite_true]
    rw [rotLitToks, seamOrder_toks i (rotPorts Cat c.1.program d.2.2.1)]
    have hk : ∀ (b : Prop) [Decidable b] (A B : PlusVarKey), keyTok (if b then A else B) =
        if b then keyTok A else keyTok B := fun _ _ _ _ => apply_ite _ _ _ _
    simp [hk, seamKeys, appP_run, ifProgram_run, optionGetD_run, hd, hr, rotInclP, rotInclToks, seamTokP, seamToks, keyTok,
      constant_run, rotPortsP_run, programP_run, sxI]
    rcases d.1.isSome <;> rcases d.2.1.isSome <;> simp <;>
      (try refine ⟨?_, ?_⟩) <;> (try refine ⟨?_, ?_⟩) <;>
      (try (split_ifs <;> rfl)) <;>
      (try (apply List.flatMap_congr; intro q _; by_cases hq : q.1 = 0 <;> simp [hq, keyTok, seamKeys]))

end Prog

end SymPlGH.Paper.Section14Record
