module

public import SymPlGH.Even.Direct.Seed.SeedValue
public import SymPlGH.Even.Direct.Seed.SeedWords

/-!
# The seed state

Lemma 14.23: the seed writes the drawing of
a seed plan with its word program: the fixed recipes of the entrance (`EntranceCoupons.fixedWords`)
followed by the words of the ribbons, spelled once each (`seedWordList`, `spellAll`). The names of
the ribbons are those of Lemma 14.23: `3 d` the leg of the corner of the dart `d`, `3 d + 1` the host
ribbon written after its corner, and `3 (8 d + t) + 2` the other ribbons of the gadget of `d`
(`seedName`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

/-- The names of the ribbons (for Lemma 14.13): the leg and the host ribbon of a dart from its original name,
the other ribbons of its gadget in the free names `≡ 2 (mod 3)`. -/
def seedName (t d : ℕ) : ℕ := if t = 4 then legName d else if t = 8 then hostName d else 3 * (8 * d + t) + 2

/-- The seed names are injective. -/
theorem seedName_inj : NamesInj seedName := by
  intro t d t' d' ht ht' h
  simp only [seedName,legName,hostName] at h
  split_ifs at h <;> omega

variable {K' : Type} [Field K'] [StarRing K'] (T : ReplayTable K')
  {Fld : Type} [Field Fld] {ι : Fld →+* K'} {block : ℕ → ℕ → Fld} {field : Bool → ℕ → ℕ → Fld}
  (E : EntranceCoupons T ι block field)

/-- The words of the seed: the two strands, the host, the strings and the decoder inputs. -/
def seedWordList : List Word :=
  [[(T.L.strand false,false)],[(T.L.strand true,false)],[(T.L.host,false)]] ++
    ([false,true].flatMap fun s => (List.range E.N).map fun j => E.str s (j + 1)) ++
    ([false,true].flatMap fun s => (List.range (E.fieldCount s)).map fun n => E.zword s n)

/-- The word program of the seed. -/
def seedProgram : WordProgram := E.fixedWords ++ spellAll E.fixedWords.length (seedWordList T E)

/-- The address of a word of the seed. -/
def seedAddr (w : Word) : ℕ := spellAddr E.fixedWords.length (seedWordList T E) ((seedWordList T E).idxOf w)

/-- The seed program spells every seed word at its address. -/
theorem seedProgram_word (w : Word) (hw : w ∈ seedWordList T E) :
    (seedProgram T E).word (seedAddr T E w) = w := by
  unfold seedProgram seedAddr
  rw [word_spellAll E.fixedWords (seedWordList T E) _ (List.idxOf_lt_length_of_mem hw)]
  exact List.getElem_idxOf (List.idxOf_lt_length_of_mem hw)

variable (nm : ℕ → ℕ → ℕ)

/-- The ribbons of the tail after the dart `d` with their words (the string of grade `g` leaving `d`). -/
def tailRibbons (s : Bool) : ℕ → ℕ → List ℕ → List (ℕ × Word)
  | g, d, [] => [(nm 0 d,E.str s g)]
  | g, d, e :: rest => (nm 0 d,E.str s g) :: (nm 1 d,E.str s 1) :: (nm 2 e,E.str s (predGrade E.N g)) ::
      tailRibbons s (predGrade E.N g) e rest

/-- The ribbons of the gadget of a vertex with their words: the legs and host ribbons of its darts,
the host ribbon after its fringe leaf, the decoder leg and input, the roots of the stems and the
tail. -/
def gadgetRibbons (v : SeedVertex) : List (ℕ × Word) :=
  v.darts.map (fun d => (nm 4 d,[(T.L.strand v.shore,false)])) ++
    v.darts.map (fun d => (nm 8 d,[(T.L.host,false)])) ++
    [(nm 7 v.first,[(T.L.host,false)]),(nm 5 v.first,[(T.L.strand v.shore,false)]),
      (nm 6 v.first,E.zword v.shore v.state)] ++
    v.rest.map (fun d => (nm 3 d,[(T.L.strand v.shore,false)])) ++
    tailRibbons T E nm v.shore (gradeOf E.N (v.rest.length + 1)) v.first v.rest

/-- The ribbons of a seed plan with their words. -/
def SeedPlan.ribbonWords (S : SeedPlan) : List (ℕ × Word) := S.verts.flatMap (gadgetRibbons T E nm)

/-- **The seed drawing** of a plan: the seed word program, the ribbons with the addresses of their
words, and the nodes. -/
def SeedPlan.macro (S : SeedPlan) : Macro :=
  (seedProgram T E,((S.ribbonWords T E nm).map fun p => (p.1,seedAddr T E p.2),S.nodes T E nm))

/-- The strand starts of the seed: every letter position of every ribbon (Lemmas 14.23 and 14.34; several
starts on one strand are allowed). -/
def seedStarts (rw : List (ℕ × Word)) : List StrandStart :=
  rw.flatMap fun p => (List.range p.2.length).map fun j => (p.1,j)

/-- **The strips of the tails of a seed plan** (Lemma 14.23: a strand runs through a strip): the output of the strip on
the stem of every dart after the first of its vertex, with the input of that strip. -/
def SeedPlan.stripPairs (S : SeedPlan) : List (ℕ × ℕ) := S.verts.flatMap fun v => v.rest.map fun d => (nm 0 d, nm 2 d)

/-- **The ribbon a seed ribbon continues**: the input of the strip whose output it is, or the ribbon itself. -/
def SeedPlan.stripSource (S : SeedPlan) (e : ℕ) : ℕ := ((S.stripPairs nm).lookup e).getD e

/-- A strip pair is the drop and strip of a later dart of a vertex. -/
theorem SeedPlan.mem_stripPairs (S : SeedPlan) {p : ℕ × ℕ} :
    p ∈ S.stripPairs nm ↔ ∃ v ∈ S.verts, ∃ d ∈ v.rest, p = (nm 0 d, nm 2 d) := by
  simp only [SeedPlan.stripPairs, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨v, hv, d, hd, rfl⟩
    exact ⟨v, hv, d, hd, rfl⟩
  · rintro ⟨v, hv, d, hd, rfl⟩
    exact ⟨v, hv, d, hd, rfl⟩

/-- A seed ribbon continues itself, or it is the output `nm 0 d` of a strip of a tail and continues its input
`nm 2 d`. -/
theorem SeedPlan.stripSource_cases (S : SeedPlan) (e : ℕ) :
    S.stripSource nm e = e ∨ ∃ v ∈ S.verts, ∃ d ∈ v.rest, e = nm 0 d ∧ S.stripSource nm e = nm 2 d := by
  unfold SeedPlan.stripSource
  cases h : (S.stripPairs nm).lookup e with
  | none => exact Or.inl rfl
  | some x =>
    right
    obtain ⟨l₁, l₂, hl, -⟩ := List.lookup_eq_some_iff.mp h
    have hmem : (e, x) ∈ S.stripPairs nm := by rw [hl]; simp
    obtain ⟨v, hv, d, hd, hp⟩ := (S.mem_stripPairs nm).mp hmem
    simp only [Prod.mk.injEq] at hp
    exact ⟨v, hv, d, hd, hp.1, by simp [hp.2]⟩

/-- **No continuation of the seed writes the ribbon another continues**: the output of a strip is the source of no
ribbon. -/
theorem SeedPlan.stripSource_ne_output (S : SeedPlan) (inj : NamesInj nm) {e e' : ℕ}
    (he' : S.stripSource nm e' ≠ e') : S.stripSource nm e ≠ e' := by
  intro h
  rcases S.stripSource_cases nm e' with h' | ⟨v, -, d, -, rfl, -⟩
  · exact he' h'
  rcases S.stripSource_cases nm e with h'' | ⟨v', -, d', -, -, h''⟩
  · rw [h''] at h
    subst h
    exact he' h''
  · rw [h''] at h
    exact absurd (inj 2 d' 0 d (by omega) (by omega) h).1 (by omega)

/-- The strips of a tail join a ribbon `nm 2 e` to a ribbon `nm 0 e` with the same word. -/
theorem tailRibbons_strip (s : Bool) : ∀ (g d : ℕ) (rest : List ℕ), ∀ e ∈ rest,
    ∃ w, (nm 2 e, w) ∈ tailRibbons T E nm s g d rest ∧ (nm 0 e, w) ∈ tailRibbons T E nm s g d rest
  | _, _, [] => fun _ he => absurd he List.not_mem_nil
  | g, d, e :: rest => fun e' he' => by
      rcases List.mem_cons.mp he' with rfl | he'
      · refine ⟨E.str s (predGrade E.N g), by simp [tailRibbons], ?_⟩
        rcases rest with _ | ⟨e'', rest⟩ <;> simp [tailRibbons]
      · obtain ⟨w, h₂, h₀⟩ := tailRibbons_strip s (predGrade E.N g) e rest e' he'
        exact ⟨w, by simp [tailRibbons, h₂], by simp [tailRibbons, h₀]⟩

/-- The two ribbons of a strip of a tail are ribbons of the seed with the same word. -/
theorem SeedPlan.stripPairs_words (S : SeedPlan) {p : ℕ × ℕ} (hp : p ∈ S.stripPairs nm) :
    ∃ w, (p.1, w) ∈ S.ribbonWords T E nm ∧ (p.2, w) ∈ S.ribbonWords T E nm := by
  obtain ⟨v, hv, d, hd, rfl⟩ := (S.mem_stripPairs nm).mp hp
  obtain ⟨w, h₂, h₀⟩ := tailRibbons_strip T E nm v.shore (gradeOf E.N (v.rest.length + 1)) v.first v.rest d hd
  have sub : ∀ x ∈ tailRibbons T E nm v.shore (gradeOf E.N (v.rest.length + 1)) v.first v.rest,
      x ∈ S.ribbonWords T E nm := fun x hx =>
    List.mem_flatMap.mpr ⟨v, hv, by simp only [gadgetRibbons, List.mem_append]; exact Or.inr hx⟩
  exact ⟨w, sub _ h₀, sub _ h₂⟩

/-- **The seed state**: the seed drawing with the entrance continuations as wiring record (every ribbon onto
itself, the output of a strip of a tail from the input of the strip), a strand start at every letter position, no
island probes and one outer component. -/
def SeedPlan.state (S : SeedPlan) : MacroState :=
  (S.macro T E nm,
    ((S.ribbonWords T E nm).map (fun p =>
        (WiringEvent.continuation,[(S.stripSource nm p.1,0,p.2.length),(p.1,0,p.2.length)])),
      (seedStarts (S.ribbonWords T E nm),([],[(0,none)]))))

/-- Looking up a key of a table with mapped values gives the mapped value. -/
theorem lookup_map_of_nodup (l : List (ℕ × Word)) (f : Word → ℕ) (nd : (l.map Prod.fst).Nodup) {p : ℕ × Word}
    (hp : p ∈ l) : (l.map fun p => (p.1,f p.2)).lookup p.1 = some (f p.2) := by
  induction l with
  | nil => simp at hp
  | cons a l ih =>
      simp only [List.map_cons,List.nodup_cons] at nd
      rcases List.mem_cons.mp hp with rfl | hp
      · simp
      · have ne : (p.1 == a.1) = false := beq_false_of_ne fun h => nd.1 (h ▸ List.mem_map_of_mem hp)
        simp only [List.map_cons,List.lookup,ne]
        exact ih nd.2 hp

/-- **The words of the seed ribbons**: a ribbon of the plan reads the word it is written with. -/
theorem macroWord_seed (S : SeedPlan) (nd : ((S.ribbonWords T E nm).map Prod.fst).Nodup) {p : ℕ × Word}
    (hp : p ∈ S.ribbonWords T E nm) (hw : p.2 ∈ seedWordList T E) : macroWord (S.macro T E nm) p.1 = p.2 := by
  unfold macroWord SeedPlan.macro
  simp only
  rw [lookup_map_of_nodup _ _ nd hp,Option.getD_some]
  exact seedProgram_word T E p.2 hw

end SymPlGH.Record.Direct
