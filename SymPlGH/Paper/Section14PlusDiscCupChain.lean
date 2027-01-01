module

public import SymPlGH.Paper.Section14PlusDiscCupPlaced
public import SymPlGH.Paper.Section14PlusDiscFamilyBandCup
public import SymPlGH.Paper.Section14PlusDiscFamilySurfRun
public import SymPlGH.Paper.Section14PlusDiscFamilyWireSim

/-!
# The letters of a cup placed in a front reach the front with the move `1` (Section 14.10, Lemma 14.47)

In the written-out term of a disc of the family, the letter `t` of a cup placed in a front (`PlacedCup`) joins the two
places `g t` and `g (2 |X| - 1 - t)` of the target of the disc by chains of bands whose moves are `1`: from the leaf of
its nested cup (`WireBands.bandCup`) the letter passes the juxtapositions and the last factors of the composites
directly, and otherwise enters a second arm without occurrences (the identities and the pairing after the disc of a
pairing; the identities and the cups around the interior of the wrap that the bend becomes), whose move is `1`
(`WireBands.free`). (`PlacedCup.chain`.)
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Paper.Section14Composite

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram ws
local notation "𝐊" => plusKinds Cat ws
local notation "𝐅" => flatten Cat ws

/-- The letter number of the cup of a string of `m` letters read at the place `u` of its target: `u` on the left, its
mirror image `2 m - 1 - u` on the right. -/
def placedCupIdx (m u : ℕ) : ℕ := if u < m then u else 2 * m - 1 - u

/-- **The pairings of a composite have no occurrences.** -/
def PairsFree (t : Term Letter (Section14Composite.Piece P)) : Prop := ∀ a ∈ t.parts, a.kind = .pairing → OccFree a.expr = true

theorem PairsFree.comp {f g : Term Letter (Section14Composite.Piece P)} (h : PairsFree (.comp f g)) : PairsFree f ∧ PairsFree g :=
  ⟨fun a ha => h a (by simp [Term.parts, ha]), fun a ha => h a (by simp [Term.parts, ha])⟩

theorem PairsFree.tensor {f g : Term Letter (Section14Composite.Piece P)} (h : PairsFree (.tensor f g)) : PairsFree f ∧ PairsFree g :=
  ⟨fun a ha => h a (by simp [Term.parts, ha]), fun a ha => h a (by simp [Term.parts, ha])⟩

/-- A composite of cups and identities has no occurrences. -/
theorem occFree_flatten_of_cups : ∀ t : Term Letter (Section14Composite.Piece P), (∀ a ∈ t.parts, ∃ Y, a = (𝐊).cup Y) →
    OccFree (𝐅 t) = true
  | .atom a, h => by
      obtain ⟨Y, rfl⟩ := h a (by simp [Term.parts])
      exact bandCup_free Cat ws _
  | .ident w, _ => rotPos_idFree Cat ws _
  | .comp f g, h => by
      simp only [flatten, OccFree, Bool.and_eq_true]
      exact ⟨occFree_flatten_of_cups f fun a ha => h a (by simp [Term.parts, ha]),
        occFree_flatten_of_cups g fun a ha => h a (by simp [Term.parts, ha])⟩
  | .tensor f g, h => by
      simp only [flatten, OccFree, Bool.and_eq_true]
      exact ⟨occFree_flatten_of_cups f fun a ha => h a (by simp [Term.parts, ha]),
        occFree_flatten_of_cups g fun a ha => h a (by simp [Term.parts, ha])⟩

/-- Each part denotes a map on its stated words: the source lengths agree. -/
theorem partsDen_runSrc_length {t : Term Letter (Section14Composite.Piece P)} (hd : PartsDen Cat ws t) (o : ℕ) :
    (runSrc (𝐖) (𝐅 t) o).length = (t.src (𝐊)).length := by
  induction t generalizing o with
  | atom a => exact (piece_lengths Cat ws (hd.1 a (by simp [Term.parts])).1 o).1
  | ident w =>
    simp only [flatten, Term.src]
    rw [rotPos_ends Cat ws]
    exact bandIds_tgt Cat ws w (partsDen_ident_iff.mp hd) o
  | comp f g ihf _ => exact ihf (partsDen_comp_iff.mp hd).1 _
  | tensor f g ihf ihg =>
    obtain ⟨hf, hg⟩ := partsDen_tensor_iff.mp hd
    rw [flatten, runSrc, List.length_append, ihf hf, ihg hg, Term.src, List.length_append]

theorem getElem?_fst_of_lt {l : List ((ℕ × ℕ) × Bool)} {k : ℕ} (h : k < l.length) :
    ∃ a, (l.map Prod.fst)[k]? = some a :=
  ⟨(l.map Prod.fst)[k]'(by simpa using h), List.getElem?_eq_getElem _⟩

theorem runSrc_ident (w : Word) (o : ℕ) : runSrc (𝐖) (𝐅 (.ident w)) o = runTgt (𝐖) (𝐅 (.ident w)) o :=
  rotPos_ends Cat ws _ o

theorem runTgt_ident_length {w : Word} (h : Cat.Listed w) (o : ℕ) :
    (runTgt (𝐖) (𝐅 (.ident w)) o).length = w.length :=
  bandIds_tgt Cat ws w h o

variable {RT : RecordDatum P.L} {H : Type} [Group H]
  {T : LiftedLetters RT P.R.letters H} {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {inProgram outP : CExpr P.R.signature → H} {X : CompressedExpansion P.R.signature}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {ρ : H} {c : CExpr P.R.signature} {y : List (Fin d)}

local notation "𝐰" => WireMove T code act inProgram outP X (𝐖) passes ρ c y
local notation "𝐛" => WireBands T code act inProgram outP X (𝐖) passes ρ c y

/-- **The cup of a string at a leaf**: its letter `t`, at the two places `t` and `2 |X| - 1 - t` of its target, is
reached from the leaf of its nested cup with the move `1`. -/
theorem cup_chain (hact : ∀ t, act t 1 = 1) {Xw : Word} (hL : Cat.Listed Xw) {l : H} {o vb : ℕ}
    (hw : 𝐛 l (𝐅 (.atom ((𝐊).cup Xw))) o vb) :
    ∀ u < 2 * Xw.length, ∃ z, ((runTgt (𝐖) (𝐅 (.atom ((𝐊).cup Xw))) o).map Prod.fst)[u]? = some z ∧
      𝐰 (o + 2 * placedCupIdx Xw.length u, 0) z 1 := by
  intro u hu
  have hlen : (Section14Composite.leafPorts Cat ws Xw).length = Xw.length := by simp [Section14Composite.leafPorts]
  have hp := bandIds_single Cat ws Xw hL
  change 𝐛 l (Cat.cupPorts ws (Section14Composite.leafPorts Cat ws Xw)) o vb at hw
  change ∃ z, ((runTgt (𝐖) (Cat.cupPorts ws (Section14Composite.leafPorts Cat ws Xw)) o).map Prod.fst)[u]? = some z ∧ _
  by_cases h : u < Xw.length
  · obtain ⟨a, b, ha, hb, hma, hmb⟩ := hw.bandCup hact hp u (by omega)
    refine ⟨a, ha, ?_⟩
    simpa [placedCupIdx, h] using hma
  · obtain ⟨a, b, ha, hb, hma, hmb⟩ := hw.bandCup hact hp (2 * Xw.length - 1 - u) (by omega)
    refine ⟨b, ?_, ?_⟩
    · rw [hlen] at hb
      rwa [show Xw.length + (Xw.length - 1 - (2 * Xw.length - 1 - u)) = u by omega] at hb
    · simpa [placedCupIdx, h] using hmb

theorem fst_append_left {l₁ l₂ : List ((ℕ × ℕ) × Bool)} {k : ℕ} (h : k < l₁.length) :
    ((l₁ ++ l₂).map Prod.fst)[k]? = (l₁.map Prod.fst)[k]? := by
  rw [List.map_append, List.getElem?_append_left (by simpa using h)]

theorem fst_append_right {l₁ l₂ : List ((ℕ × ℕ) × Bool)} {k : ℕ} (h : l₁.length ≤ k) :
    ((l₁ ++ l₂).map Prod.fst)[k]? = (l₂.map Prod.fst)[k - l₁.length]? := by
  rw [List.map_append, List.getElem?_append_right (by simpa using h), List.length_map]

theorem compressedBase_nil (e : CExpr P.R.signature) (o : ℕ) : compressedBase e [] o = o := by
  cases e <;> rfl

theorem listed_nil_word : Cat.Listed ([] : Word) := fun a ha => by simp at ha

theorem runTgt_fT (A B : Term Letter (Section14Composite.Piece P)) (o : ℕ) :
    runTgt (𝐖) (𝐅 (.tensor A B)) o = runTgt (𝐖) (𝐅 A) o ++ runTgt (𝐖) (𝐅 B) (o + leafCount (𝐅 A)) := rfl

theorem runSrc_fT (A B : Term Letter (Section14Composite.Piece P)) (o : ℕ) :
    runSrc (𝐖) (𝐅 (.tensor A B)) o = runSrc (𝐖) (𝐅 A) o ++ runSrc (𝐖) (𝐅 B) (o + leafCount (𝐅 A)) := rfl

theorem runTgt_fC (A B : Term Letter (Section14Composite.Piece P)) (o : ℕ) :
    runTgt (𝐖) (𝐅 (.comp A B)) o = runTgt (𝐖) (𝐅 B) (o + leafCount (𝐅 A)) := rfl

theorem runSrc_fC (A B : Term Letter (Section14Composite.Piece P)) (o : ℕ) :
    runSrc (𝐖) (𝐅 (.comp A B)) o = runSrc (𝐖) (𝐅 A) o := rfl

mutual
/-- **The letters of a cup placed in a front reach the front with the move `1`**: in the written-out term of a disc
of the family where the cup of `X` stands at the path `Q` with the places `g`, the letter number `u < 2 |X|` of its
target, at the place `g u` of the target of the disc, is reached from the leaf of its nested cup (the letter
`placedCupIdx |X| u` of the cup) by a chain of bands with the move `1`. -/
theorem PlacedCup.chain (hact : ∀ t, act t 1 = 1) :
    ∀ {D : Disc Letter (Section14Composite.Piece P)} {Xw : Word} {Q : List Step} {g : ℕ → ℕ},
    PlacedCup (𝐊) D Xw Q g → D.Valid (𝐊) → PartsDen Cat ws (D.term (𝐊)) → PairsFree (D.term (𝐊)) →
    ∀ {l : H} {o vb : ℕ}, 𝐛 l (𝐅 (D.term (𝐊))) o vb → ∀ u < 2 * Xw.length,
      ∃ z, ((runTgt (𝐖) (𝐅 (D.term (𝐊))) o).map Prod.fst)[g u]? = some z ∧
        𝐰 (compressedBase (𝐅 (D.term (𝐊))) Q o + 2 * placedCupIdx Xw.length u, 0) z 1
  | _, Xw, _, g, .bend hg, _, hd, _, l, o, vb, hw, u, hu => by
      have hL : Cat.Listed Xw := fun a ha =>
        (hd.1 ((𝐊).cup Xw) (by simp [Disc.term, Term.parts])).2.2 a
          (show a ∈ Xw ++ _ from List.mem_append_left _ ha)
      obtain ⟨z, hz, hm⟩ := cup_chain hact hL hw u hu
      rw [hg u hu, compressedBase_nil]
      exact ⟨z, hz, hm⟩
  | _, Xw, _, g, @PlacedCup.wrapCup _ _ _ _ G _ hG hg, hv, hd, _, l, o, vb, hw, u, hu => by
      obtain ⟨h1, h2⟩ := partsDen_comp_iff.mp hd
      obtain ⟨-, hcup⟩ := partsDen_tensor_iff.mp h1
      obtain ⟨h3, h4⟩ := partsDen_comp_iff.mp h2
      obtain ⟨hiX, hiXd⟩ := partsDen_tensor_iff.mp h3
      obtain ⟨-, h5⟩ := partsDen_tensor_iff.mp h4
      obtain ⟨hdG, -⟩ := partsDen_tensor_iff.mp h5
      have hLX := partsDen_ident_iff.mp hiX
      have hLXd := partsDen_ident_iff.mp hiXd
      have hport : G.port = [] := by
        have := hv.2.2.2.2.1
        simpa [Term.tgt] using this
      have hsrcG : ∀ o', (runSrc (𝐖) (𝐅 (G.term (𝐊))) o') = [] := fun o' => by
        apply List.eq_nil_of_length_eq_zero
        rw [partsDen_runSrc_length hdG, (Disc.term_typed (𝐊) G hv.1).2.1, hport]; rfl
      have hnil : ∀ o', runTgt (𝐖) (𝐅 (.ident ([] : Word))) o' = [] := fun o' =>
        List.eq_nil_of_length_eq_zero (runTgt_ident_length listed_nil_word o')
      have hfreeB : OccFree (𝐅 (Term.comp (.tensor (.ident Xw) (.ident (dualStr (𝐊) Xw)))
          (.tensor (.ident Xw) (.tensor (G.term (𝐊)) (.ident (dualStr (𝐊) Xw)))))) = true := by
        simp [flatten, OccFree, rotPos_idFree, occFree_flatten_of_cups _ hG]
      have hfreeR : OccFree (𝐅 (Term.tensor (.ident Xw) (.tensor (G.term (𝐊)) (.ident (dualStr (𝐊) Xw)))))
          = true := by
        simp [flatten, OccFree, rotPos_idFree, occFree_flatten_of_cups _ hG]
      -- the leaf of the cup
      obtain ⟨a, ha, hma⟩ := cup_chain hact hLX hw.comp_left.tensor_right u hu
      have ha1 : ((runTgt (𝐖) (𝐅 (Term.tensor (.ident ([] : Word)) (.atom ((𝐊).cup Xw)))) o).map
          Prod.fst)[u]? = some a := by
        rw [runTgt_fT, hnil, List.nil_append]; exact ha
      -- the first band
      obtain ⟨b, hb⟩ := getElem?_fst_of_lt (l := runTgt (𝐖)
        (𝐅 (Term.tensor (.ident Xw) (.ident (dualStr (𝐊) Xw))))
          (o + leafCount (𝐅 (Term.tensor (.ident ([] : Word)) (.atom ((𝐊).cup Xw)))))) (k := u)
        (by rw [runTgt_fT, List.length_append, runTgt_ident_length hLX, runTgt_ident_length hLXd, len_dualStr]
            omega)
      have hm1 : 𝐰 a b 1 := hw.free hact hfreeB ha1 (by
        rw [runSrc_fC, runSrc_fT, runSrc_ident, runSrc_ident, ← runTgt_fT]; exact hb)
      -- the second band
      obtain ⟨b', hb'⟩ := getElem?_fst_of_lt (l := runSrc (𝐖)
        (𝐅 (Term.tensor (.ident Xw) (.tensor (G.term (𝐊)) (.ident (dualStr (𝐊) Xw)))))
          (o + leafCount (𝐅 (Term.tensor (.ident ([] : Word)) (.atom ((𝐊).cup Xw)))) +
            leafCount (𝐅 (Term.tensor (.ident Xw) (.ident (dualStr (𝐊) Xw)))))) (k := u)
        (by rw [runSrc_fT, runSrc_fT, hsrcG, List.nil_append, List.length_append, runSrc_ident, runSrc_ident,
              runTgt_ident_length hLX, runTgt_ident_length hLXd, len_dualStr]
            omega)
      have hm2 : 𝐰 b b' 1 := hw.comp_right.free hact hfreeR hb hb'
      have hcb : compressedBase (𝐅 (Disc.term (𝐊) (.wrap [] Xw (.ident Xw) G))) [Step.compL, Step.tens_r] o =
          o + leafCount (𝐅 (Term.ident ([] : Word))) := compressedBase_nil _ _
      rw [hcb]
      refine ⟨b', ?_, (hma.trans_one_right hm1).trans_one_right hm2⟩
      -- the place in the front
      simp only [Disc.term]
      rw [runTgt_fC, runTgt_fC, runTgt_fT, runTgt_fT, hg u hu]
      rw [runSrc_fT, runSrc_fT, hsrcG, List.nil_append, runSrc_ident, runSrc_ident] at hb'
      split_ifs with hx
      · rw [fst_append_left (by rw [runTgt_ident_length hLX]; exact hx)]
        rwa [fst_append_left (by rw [runTgt_ident_length hLX]; exact hx)] at hb'
      · have hGf := PartsDen.front_length hdG hv.1 (o + leafCount (𝐅 (Term.tensor (.ident ([] : Word))
          (.atom ((𝐊).cup Xw)))) + leafCount (𝐅 (Term.tensor (.ident Xw) (.ident (dualStr (𝐊) Xw)))) +
            leafCount (𝐅 (.ident Xw)))
        rw [fst_append_right (by rw [runTgt_ident_length hLX]; omega), runTgt_ident_length hLX,
          fst_append_right (by rw [hGf]; omega), hGf]
        rw [fst_append_right (by rw [runTgt_ident_length hLX]; omega), runTgt_ident_length hLX] at hb'
        rwa [show u + (Disc.front (𝐊) G).length - Xw.length - (Disc.front (𝐊) G).length = u - Xw.length by omega]
  | _, Xw, _, g, @PlacedCup.wrap _ _ _ d _ Q f _ p Y chi h hg, hv, hd, hpf, l, o, vb, hw, u, hu => by
      obtain ⟨-, h2⟩ := partsDen_comp_iff.mp hd
      obtain ⟨-, h4⟩ := partsDen_comp_iff.mp h2
      obtain ⟨hiY, h5⟩ := partsDen_tensor_iff.mp h4
      obtain ⟨hdd, -⟩ := partsDen_tensor_iff.mp h5
      have hpd := (PairsFree.tensor (PairsFree.tensor (PairsFree.comp (PairsFree.comp hpf).2).2).2).1
      have hw' := hw.comp_right.comp_right.tensor_right.tensor_left
      obtain ⟨z, hz, hm⟩ := PlacedCup.chain hact h hv.1 hdd hpd hw' u hu
      refine ⟨z, ?_, hm⟩
      have hlt := PlacedCup.lt h hv.1 u hu
      rw [← PartsDen.front_length hdd hv.1 (o + leafCount (𝐅 (Term.tensor (.ident p) (.atom ((𝐊).cup Y)))) +
        leafCount (𝐅 (Term.tensor chi (.ident (dualStr (𝐊) Y)))) + leafCount (𝐅 (.ident Y)))] at hlt
      have hLY := partsDen_ident_iff.mp hiY
      change ((runTgt (𝐖) (𝐅 (.ident Y)) _ ++ (runTgt (𝐖) (𝐅 (d.term (𝐊))) _ ++ _)).map Prod.fst)[g u]? = some z
      rw [hg u hu, fst_append_right (by rw [runTgt_ident_length hLY]; omega), runTgt_ident_length hLY,
        Nat.add_sub_cancel_left, fst_append_left hlt]
      exact hz
  | _, Xw, _, g, @PlacedCup.pairing _ _ _ d _ Q f _ L Y R pp h hs hg, hv, hd, hpf, l, o, vb, hw, u, hu => by
      obtain ⟨hdd, h2⟩ := partsDen_comp_iff.mp hd
      obtain ⟨hiL, h3⟩ := partsDen_tensor_iff.mp h2
      obtain ⟨hpp, hiR⟩ := partsDen_tensor_iff.mp h3
      have hLL := partsDen_ident_iff.mp hiL
      have hLR := partsDen_ident_iff.mp hiR
      have hpd := (PairsFree.comp hpf).1
      obtain ⟨z, hz, hm⟩ := PlacedCup.chain hact h hv.1 hdd hpd hw.comp_left u hu
      have hppd := hpp.1 pp (by simp [Term.parts])
      have hlens := piece_lengths Cat ws hppd.1
      have hsrc : pp.src = Y ++ dualStr (𝐊) Y := hv.2.2.2.1
      have htgt : pp.tgt = [] := hv.2.2.2.2
      have hocc : OccFree pp.expr = true := hpf pp (by simp [Disc.term, Term.parts]) hv.2.2.1
      have hfreeR : OccFree (𝐅 (Term.tensor (.ident L) (.tensor (.atom pp) (.ident R)))) = true := by
        simp [flatten, OccFree, rotPos_idFree, hocc]
      have hlt := PlacedCup.lt h hv.1 u hu
      have hfr := hv.2.1
      have hlf : (Disc.front (𝐊) d).length = L.length + 2 * Y.length + R.length := by
        rw [hfr]; simp [len_dualStr]; omega
      set o1 := o + leafCount (𝐅 (d.term (𝐊))) with ho1
      have hS : (runSrc (𝐖) (𝐅 (Term.tensor (.ident L) (.tensor (.atom pp) (.ident R)))) o1) =
          runTgt (𝐖) (𝐅 (.ident L)) o1 ++ (runSrc (𝐖) pp.expr (o1 + leafCount (𝐅 (.ident L))) ++
            runTgt (𝐖) (𝐅 (.ident R)) (o1 + leafCount (𝐅 (.ident L)) + leafCount pp.expr)) := by
        simp only [flatten, runSrc, rotPos_ends Cat ws]
      have hT : (runTgt (𝐖) (𝐅 (Term.tensor (.ident L) (.tensor (.atom pp) (.ident R)))) o1) =
          runTgt (𝐖) (𝐅 (.ident L)) o1 ++ (runTgt (𝐖) pp.expr (o1 + leafCount (𝐅 (.ident L))) ++
            runTgt (𝐖) (𝐅 (.ident R)) (o1 + leafCount (𝐅 (.ident L)) + leafCount pp.expr)) := by
        simp only [flatten, runTgt]
      have hE := (hlens (o1 + leafCount (𝐅 (.ident L)))).1
      have hE' := (hlens (o1 + leafCount (𝐅 (.ident L)))).2
      rw [hsrc, List.length_append, len_dualStr, ← Nat.two_mul] at hE
      rw [htgt, List.length_nil] at hE'
      have hnilE := List.eq_nil_of_length_eq_zero hE'
      have hlenS : (runSrc (𝐖) (𝐅 (Term.tensor (.ident L) (.tensor (.atom pp) (.ident R)))) o1).length =
          L.length + 2 * Y.length + R.length := by
        rw [hS]; simp only [List.length_append, runTgt_ident_length hLL, runTgt_ident_length hLR, hE]; omega
      obtain ⟨b, hb⟩ := getElem?_fst_of_lt (l := runSrc (𝐖)
        (𝐅 (Term.tensor (.ident L) (.tensor (.atom pp) (.ident R)))) o1) (k := f u) (by omega)
      have hm2 : 𝐰 z b 1 := hw.free hact hfreeR hz hb
      refine ⟨b, ?_, hm.trans_one_right hm2⟩
      change ((runTgt (𝐖) (𝐅 (Term.tensor (.ident L) (.tensor (.atom pp) (.ident R)))) o1).map
        Prod.fst)[g u]? = some b
      rw [hT, hnilE, List.nil_append]
      rw [hS] at hb
      rw [hg u hu]
      rcases hs u hu with hx | hx
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hx), fst_append_left (by rw [runTgt_ident_length hLL]; exact hx)]
        rwa [fst_append_left (by rw [runTgt_ident_length hLL]; exact hx)] at hb
      · rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), fst_append_right (by rw [runTgt_ident_length hLL]; omega),
          runTgt_ident_length hLL]
        rw [fst_append_right (by rw [runTgt_ident_length hLL]; omega), runTgt_ident_length hLL,
          fst_append_right (by rw [hE]; omega), hE] at hb
        rwa [show f u - 2 * Y.length - L.length = f u - L.length - 2 * Y.length by omega]
  | _, Xw, _, g, @PlacedCup.bendFront _ _ _ d _ Q f _ q Y h hg, hv, hd, hpf, l, o, vb, hw, u, hu => by
      obtain ⟨-, h2⟩ := partsDen_comp_iff.mp hd
      obtain ⟨hdd, -⟩ := partsDen_tensor_iff.mp h2
      have hpd := (PairsFree.tensor (PairsFree.comp hpf).2).1
      obtain ⟨z, hz, hm⟩ := PlacedCup.chain hact h hv.1 hdd hpd hw.comp_right.tensor_left u hu
      refine ⟨z, ?_, hm⟩
      have hlt := PlacedCup.lt h hv.1 u hu
      rw [← PartsDen.front_length hdd hv.1 (o + leafCount (𝐅 (Term.tensor (.ident q) (.atom ((𝐊).cup Y)))))]
        at hlt
      change ((runTgt (𝐖) (𝐅 (d.term (𝐊))) _ ++ _).map Prod.fst)[g u]? = some z
      rw [hg u hu, fst_append_left hlt]
      exact hz
  | _, Xw, _, g, @PlacedCup.loc _ _ _ b _ Q _ p none h, hv, hd, hpf, l, o, vb, hw, u, hu =>
      PlacedCupB.chain hact h hv.1 hd hpf hw u hu
  | _, Xw, _, g, @PlacedCup.loc _ _ _ b _ Q _ p (some lt) h, hv, hd, hpf, l, o, vb, hw, u, hu =>
      PlacedCupB.chain hact h hv.1 (partsDen_comp_iff.mp hd).2 (PairsFree.comp hpf).2 hw.comp_right u hu

/-- The letters of a cup placed in a front of a construction (C1). -/
theorem PlacedCupB.chain (hact : ∀ t, act t 1 = 1) :
    ∀ {b : Body Letter (Section14Composite.Piece P)} {Xw : Word} {Q : List Step} {g : ℕ → ℕ},
    PlacedCupB (𝐊) b Xw Q g → b.Valid (𝐊) → PartsDen Cat ws (b.term (𝐊)) → PairsFree (b.term (𝐊)) →
    ∀ {l : H} {o vb : ℕ}, 𝐛 l (𝐅 (b.term (𝐊))) o vb → ∀ u < 2 * Xw.length,
      ∃ z, ((runTgt (𝐖) (𝐅 (b.term (𝐊))) o).map Prod.fst)[g u]? = some z ∧
        𝐰 (compressedBase (𝐅 (b.term (𝐊))) Q o + 2 * placedCupIdx Xw.length u, 0) z 1
  | _, Xw, _, g, @PlacedCupB.here _ _ _ d _ Q _ r h, hv, hd, hpf, l, o, vb, hw, u, hu => by
      obtain ⟨hdd, -⟩ := partsDen_tensor_iff.mp hd
      obtain ⟨z, hz, hm⟩ := PlacedCup.chain hact h hv.1 hdd (PairsFree.tensor hpf).1 hw.tensor_left u hu
      refine ⟨z, ?_, hm⟩
      have hlt := PlacedCup.lt h hv.1 u hu
      rw [← PartsDen.front_length hdd hv.1 o] at hlt
      change ((runTgt (𝐖) (𝐅 (d.term (𝐊))) o ++ _).map Prod.fst)[g u]? = some z
      rw [fst_append_left hlt]
      exact hz
  | _, Xw, _, g, @PlacedCupB.disc _ _ _ r _ Q f _ d h hg, hv, hd, hpf, l, o, vb, hw, u, hu => by
      obtain ⟨hdd, hdr⟩ := partsDen_tensor_iff.mp hd
      obtain ⟨z, hz, hm⟩ := PlacedCupB.chain hact h hv.2 hdr (PairsFree.tensor hpf).2 hw.tensor_right u hu
      refine ⟨z, ?_, hm⟩
      have hf := PartsDen.front_length hdd hv.1 o
      change ((runTgt (𝐖) (𝐅 (d.term (𝐊))) o ++ _).map Prod.fst)[g u]? = some z
      rw [hg u hu, fst_append_right (by rw [hf]; omega), hf, Nat.add_sub_cancel_left]
      exact hz
  | _, Xw, _, g, @PlacedCupB.leg _ _ _ r _ Q f _ w h hg, hv, hd, hpf, l, o, vb, hw, u, hu => by
      obtain ⟨hiw, hdr⟩ := partsDen_tensor_iff.mp hd
      obtain ⟨z, hz, hm⟩ := PlacedCupB.chain hact h hv hdr (PairsFree.tensor hpf).2 hw.tensor_right u hu
      refine ⟨z, ?_, hm⟩
      have hf := runTgt_ident_length (ws := ws) (partsDen_ident_iff.mp hiw) o
      change ((runTgt (𝐖) (𝐅 (.ident w)) o ++ _).map Prod.fst)[g u]? = some z
      rw [hg u hu, fst_append_right (by rw [hf]; omega), hf, Nat.add_sub_cancel_left]
      exact hz
end

end SymPlGH.Paper.Section14Record
