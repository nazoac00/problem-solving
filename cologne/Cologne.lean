module
public import Mathlib

/-!
# Cologne: connected quarter-turn dissections of finite square-grid boards

Cells are labelled by the integer coordinates of their centres. Integer offsets
in `quarter` allow both cell-centred and grid-vertex-centred rotations.

The main result is `uniqueness : Uniqueness`. The final theorem
`polyomino_uniqueness` gives the same conclusion for equality of the closed
geometric pieces, with arbitrary rotation centres and either order of the pieces.
The proof first determines the possible outermost cells, then constructs
disjoint periodic obstacles and follows a route between them by finite grid
refinements. The planar crossing lemma used along the way is proved here by
counting increments around a finite square mesh.
-/
@[expose] public section
namespace Cologne

abbrev Cell := ℤ × ℤ

/-- Two cells share a side. -/
def Adjacent (p q : Cell) : Prop :=
  q = (p.1 + 1, p.2) ∨ q = (p.1 - 1, p.2) ∨
  q = (p.1, p.2 + 1) ∨ q = (p.1, p.2 - 1)

/-- Walks keep all vertices, including their endpoints, in the given piece. -/
inductive Walk (A : Finset Cell) : Cell → Cell → Type where
  | nil {p : Cell} (hp : p ∈ A) : Walk A p p
  | snoc {p q r : Cell} (w : Walk A p q) (e : Adjacent q r) (hr : r ∈ A) :
      Walk A p r

def Connected (A : Finset Cell) : Prop :=
  ∀ p ∈ A, ∀ q ∈ A, Nonempty (Walk A p q)

def quarter (t p : Cell) : Cell := (t.1 - p.2, t.2 + p.1)

def half (t p : Cell) : Cell := quarter t (quarter t p)

/-- Twice the geometric rotation centre, in cell-centre coordinates. -/
def twiceCenter (t : Cell) : Cell := (t.1 - t.2, t.1 + t.2)

theorem twiceCenter_injective : Function.Injective twiceCenter := by
  rintro ⟨x,y⟩ ⟨u,v⟩ h
  simp [twiceCenter] at h
  exact Prod.ext (by dsimp; omega) (by dsimp; omega)

theorem quarter_injective (t : Cell) : Function.Injective (quarter t) := by
  rintro ⟨x,y⟩ ⟨u,v⟩ h
  simp [quarter] at h
  exact Prod.ext h.2 h.1

@[simp] theorem quarter_four (t p : Cell) :
    quarter t (quarter t (quarter t (quarter t p))) = p := by
  apply Prod.ext <;> dsimp [quarter] <;> omega

/-- The order is chosen so that the rotation from the first piece to the second
is counterclockwise. The conclusion identifies both orders. -/
structure Split (S : Finset Cell) where
  first : Finset Cell
  second : Finset Cell
  shift : Cell
  inhabited_first : first.Nonempty
  inhabited_second : second.Nonempty
  connected_first : Connected first
  connected_second : Connected second
  apart : Disjoint first second
  cover : first ∪ second = S
  rotated : first.image (quarter shift) = second

def SamePartition {S : Finset Cell} (u v : Split S) : Prop :=
  (u.first = v.first ∧ u.second = v.second) ∨
  (u.first = v.second ∧ u.second = v.first)

/-- The general uniqueness statement, including any two choices of centre. -/
def Uniqueness : Prop := ∀ (S : Finset Cell) (u v : Split S), SamePartition u v

namespace Walk
variable {A : Finset Cell} {p q : Cell}

theorem start_mem (w : Walk A p q) : p ∈ A := by
  induction w with
  | nil hp => exact hp
  | snoc _ _ _ ih => exact ih

theorem end_mem (w : Walk A p q) : q ∈ A := by
  cases w with
  | nil hp => exact hp
  | snoc _ _ hr => exact hr

end Walk

/-! ## Winding along grid walks

The four quadrants are numbered counterclockwise. A vertical edge crossing
the positive horizontal ray contributes the correction for the cut between
quadrants 3 and 0. All winding calculations use only integers.
-/
private def cw (p : Cell) : Cell := (p.2, -p.1)

private def sector (p : Cell) : ℤ :=
  if 0 < p.1 ∧ 0 ≤ p.2 then 0
  else if 0 < p.2 ∧ p.1 ≤ 0 then 1
  else if p.1 < 0 ∧ p.2 ≤ 0 then 2 else 3

private def slit (p q : Cell) : ℤ :=
  if p.2 < 0 ∧ 0 ≤ q.2 ∧ 0 < q.1 then 1
  else if q.2 < 0 ∧ 0 ≤ p.2 ∧ 0 < p.1 then -1 else 0

private def inc (p q : Cell) : ℤ := sector q - sector p + 4 * slit p q

private def jump (p : Cell) : ℤ := if 0 < p.1 ∧ 0 ≤ p.2 then 1 else 0

private theorem sector_cw (p : Cell) (hp : p ≠ (0,0)) :
    sector (cw p) = sector p - 1 + 4 * jump p := by
  rcases p with ⟨x,y⟩
  simp only [ne_eq, Prod.mk.injEq] at hp
  unfold sector cw jump
  dsimp only
  split_ifs <;> omega

private theorem slit_cw (p q : Cell) (e : Adjacent p q)
    (hp : p ≠ (0,0)) (hq : q ≠ (0,0)) :
    slit (cw p) (cw q) + jump q = slit p q + jump p := by
  rcases p with ⟨x,y⟩
  rcases e with rfl | rfl | rfl | rfl <;>
    simp only [ne_eq, Prod.mk.injEq] at hp hq <;>
    dsimp only at * <;> simp (disch := omega) [slit, cw, jump] <;> split_ifs <;> omega

private theorem inc_cw (p q : Cell) (e : Adjacent p q)
    (hp : p ≠ (0,0)) (hq : q ≠ (0,0)) :
    inc (cw p) (cw q) = inc p q := by
  unfold inc
  rw [sector_cw _ hp, sector_cw _ hq]
  have := slit_cw p q e hp hq
  omega

set_option maxHeartbeats 2000000 in
/-- The winding around a pair of unit steps vanishes as long as all four
vertices avoid the origin. The steps may be parallel or opposed. -/
private theorem inc_face (a b c d : Cell) (eb : Adjacent a b) (ec : Adjacent a c)
    (hd : d = (b.1 + c.1 - a.1, b.2 + c.2 - a.2))
    (ha : a ≠ (0,0)) (hb : b ≠ (0,0)) (hc : c ≠ (0,0)) (hn : d ≠ (0,0)) :
    inc a b + inc b d = inc a c + inc c d := by
  suffices slit a b + slit b d = slit a c + slit c d by
    unfold inc
    omega
  subst d
  rcases a with ⟨x,y⟩
  rcases eb with rfl | rfl | rfl | rfl <;>
    rcases ec with rfl | rfl | rfl | rfl <;>
    simp only [ne_eq, Prod.mk.injEq] at ha hb hc hn <;>
    dsimp only at * <;> simp (disch := omega) [slit] <;> split_ifs <;> omega

private def change {A : Finset Cell} {p q : Cell} (w : Walk A p q) (f : Cell → Cell) : ℤ :=
  match w with
  | .nil _ => 0
  | .snoc (q := a) (r := b) w _ _ => change w f + inc (f a) (f b)

private theorem change_mod {A : Finset Cell} {p q : Cell} (w : Walk A p q) (f : Cell → Cell) :
    ∃ k : ℤ, change w f = sector (f q) - sector (f p) + 4*k := by
  induction w with
  | nil => exact ⟨0, by simp [change]⟩
  | @snoc q r w _ _ ih =>
    obtain ⟨k,hk⟩ := ih
    exact ⟨k + slit (f q) (f r), by dsimp [change, inc]; omega⟩

private theorem change_cw {A : Finset Cell} {p q : Cell} (w : Walk A p q) (f : Cell → Cell)
    (edges : ∀ a b, Adjacent a b → Adjacent (f a) (f b))
    (avoid : ∀ a ∈ A, f a ≠ (0,0)) :
    change w (fun a => cw (f a)) = change w f := by
  induction w with
  | nil => rfl
  | @snoc q r w e hr ih =>
    simp only [change, ih, inc_cw _ _ (edges _ _ e) (avoid _ w.end_mem) (avoid _ hr)]

/-! ## Two paths and a quarter turn -/

/-- Sum the elementary face identity over the Cartesian product of two walks. -/
private theorem rectangle {A B : Finset Cell} {p q u v : Cell}
    (wx : Walk A p q) (wy : Walk B u v) (F : Cell → Cell → Cell)
    (face : ∀ a ∈ A, ∀ b ∈ A, Adjacent a b →
      ∀ c ∈ B, ∀ d ∈ B, Adjacent c d →
      inc (F a c) (F b c) + inc (F b c) (F b d) =
        inc (F a c) (F a d) + inc (F a d) (F b d)) :
    change wx (fun x => F x u) + change wy (F q) =
      change wy (F p) + change wx (fun x => F x v) := by
  have strip (a b : Cell) (ha : a ∈ A) (hb : b ∈ A) (e : Adjacent a b) :
      inc (F a u) (F b u) + change wy (F b) =
        change wy (F a) + inc (F a v) (F b v) := by
    induction wy with
    | nil => simp [change]
    | @snoc c d w f hd ih =>
      have := face a ha b hb e c w.end_mem d hd f
      simp only [change]
      omega
  induction wx with
  | nil => simp [change]
  | @snoc a b w e hb ih =>
    have := strip a b w.end_mem hb e
    simp only [change]
    omega

private def diff (t x y : Cell) : Cell :=
  (x.1 - (quarter t y).1, x.2 - (quarter t y).2)

private theorem diff_ne {t x y : Cell} (h : x ≠ quarter t y) : diff t x y ≠ (0,0) := by
  intro he
  apply h
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  dsimp only [diff] at h₁ h₂
  exact Prod.ext (by omega) (by omega)

private theorem diff_adj_left (t y : Cell) {a b : Cell} (h : Adjacent a b) :
    Adjacent (diff t a y) (diff t b y) := by
  rcases h with rfl | rfl | rfl | rfl <;> simp [Adjacent, diff] <;> omega

private theorem diff_adj_right (t x : Cell) {a b : Cell} (h : Adjacent a b) :
    Adjacent (diff t x a) (diff t x b) := by
  rcases h with rfl | rfl | rfl | rfl <;> simp [Adjacent, diff, quarter] <;> omega

private theorem diff_face (t a b c d : Cell) :
    diff t b d = ((diff t b c).1 + (diff t a d).1 - (diff t a c).1,
                  (diff t b c).2 + (diff t a d).2 - (diff t a c).2) := by
  apply Prod.ext <;> dsimp [diff] <;> omega

private theorem diff_half_left (t p z : Cell) :
    diff t (half t p) z = cw (diff t z p) := by
  apply Prod.ext <;> dsimp [diff, half, quarter, cw] <;> omega

private theorem diff_half_right (t p z : Cell) :
    diff t p z = cw (diff t z (half t p)) := by
  apply Prod.ext <;> dsimp [diff, half, quarter, cw] <;> omega

/-- A grid walk joining two opposite points meets its rotated copy. This is
valid for any walk, with arbitrary self-intersections and arbitrary centre. -/
theorem walk_meets_quarter {A : Finset Cell} (t p : Cell) (w : Walk A p (half t p)) :
    ∃ x ∈ A, ∃ y ∈ A, x = quarter t y := by
  by_contra! h
  have avoid (x : Cell) (hx : x ∈ A) (y : Cell) (hy : y ∈ A) :
      diff t x y ≠ (0,0) := diff_ne (h x hx y hy)
  have grid := rectangle w w (diff t) (by
    intro a ha b hb e c hc d hd f
    exact inc_face _ _ _ _ (diff_adj_left t c e) (diff_adj_right t a f)
      (diff_face t a b c d) (avoid a ha c hc) (avoid b hb c hc)
      (avoid a ha d hd) (avoid b hb d hd))
  have right : change w (diff t (half t p)) = change w (fun z => diff t z p) := by
    calc
      _ = change w (fun z => cw (diff t z p)) := by
        congr 1
        funext z
        exact diff_half_left t p z
      _ = _ := change_cw w _ (fun _ _ => diff_adj_left t p)
        (fun a ha => avoid a ha p w.start_mem)
  have left : change w (diff t p) = change w (fun z => diff t z (half t p)) := by
    calc
      _ = change w (fun z => cw (diff t z (half t p))) := by
        congr 1
        funext z
        exact diff_half_right t p z
      _ = _ := change_cw w _ (fun _ _ => diff_adj_left t (half t p))
        (fun a ha => avoid a ha _ w.end_mem)
  obtain ⟨k, hk⟩ := change_mod w (fun z => diff t z p)
  obtain ⟨l, hl⟩ := change_mod w (fun z => diff t z (half t p))
  have hb := sector_cw _ (avoid p w.start_mem p w.start_mem)
  have ht := sector_cw _ (avoid _ w.end_mem _ w.end_mem)
  rw [← diff_half_left t p p] at hb
  rw [← diff_half_right t p (half t p)] at ht
  omega

namespace Split
variable {S : Finset Cell} (s : Split S)

theorem mem_board {p : Cell} : p ∈ S ↔ p ∈ s.first ∨ p ∈ s.second := by
  calc
    p ∈ S ↔ p ∈ s.first ∪ s.second := Iff.of_eq (congrArg (fun T => p ∈ T) s.cover.symm)
    _ ↔ _ := Finset.mem_union

theorem mem_second {p : Cell} : p ∈ s.second ↔ ∃ a ∈ s.first, quarter s.shift a = p := by
  rw [← s.rotated, Finset.mem_image]

theorem quarter_mem {p : Cell} (h : p ∈ s.first) : quarter s.shift p ∈ s.second :=
  s.mem_second.mpr ⟨p,h,rfl⟩

theorem distinct {p q : Cell} (hp : p ∈ s.first) (hq : q ∈ s.first) :
    p ≠ quarter s.shift q := fun he =>
  Finset.disjoint_left.mp s.apart hp (he ▸ s.quarter_mem hq)

theorem half_not_first {p : Cell} (hp : p ∈ s.first) : half s.shift p ∉ s.first := by
  intro h
  obtain ⟨w⟩ := s.connected_first p hp _ h
  obtain ⟨x, hx, y, hy, eq⟩ := walk_meets_quarter s.shift p w
  exact s.distinct hx hy eq

theorem half_not_board {p : Cell} (hp : p ∈ S) : half s.shift p ∉ S := by
  intro h
  rcases s.mem_board.mp hp with ha | hb
  · rcases s.mem_board.mp h with hc | hd
    · exact s.half_not_first ha hc
    · obtain ⟨q, hq, eq⟩ := s.mem_second.mp hd
      have hq' : q = quarter s.shift p := quarter_injective s.shift eq
      exact s.distinct hq ha hq'
  · obtain ⟨q, hq, rfl⟩ := s.mem_second.mp hb
    rcases s.mem_board.mp h with hc | hd
    · exact s.distinct hq hc (quarter_four s.shift q).symm
    · obtain ⟨r, hr, eq⟩ := s.mem_second.mp hd
      have eq' : r = half s.shift q := quarter_injective s.shift eq
      exact s.half_not_first hq (eq' ▸ hr)

/-- Reconstruct the first piece using the board and the rotation alone. -/
theorem first_iff {p : Cell} : p ∈ s.first ↔ p ∈ S ∧ quarter s.shift p ∈ S := by
  constructor
  · intro hp
    exact ⟨s.mem_board.mpr (.inl hp), s.mem_board.mpr (.inr (s.quarter_mem hp))⟩
  · rintro ⟨hp, hq⟩
    rcases s.mem_board.mp hp with hf | hs
    · exact hf
    · obtain ⟨a, ha, rfl⟩ := s.mem_second.mp hs
      exact (s.half_not_board (s.mem_board.mpr (.inl ha)) hq).elim

theorem second_iff {p : Cell} : p ∈ s.second ↔ p ∈ S ∧ p ∉ s.first := by
  constructor
  · exact fun h => ⟨s.mem_board.mpr (.inr h), fun hf => Finset.disjoint_left.mp s.apart hf h⟩
  · rintro ⟨h, hf⟩
    exact (s.mem_board.mp h).resolve_left hf

end Split

/-- The two ordered pieces agree whenever the geometric centres agree. -/
theorem uniqueness_same_center {S : Finset Cell} (u v : Split S)
    (h : twiceCenter u.shift = twiceCenter v.shift) :
    u.first = v.first ∧ u.second = v.second := by
  have ht := twiceCenter_injective h
  have hf : u.first = v.first := by
    ext p
    rw [u.first_iff, v.first_iff, ht]
  refine ⟨hf, ?_⟩
  ext p
  rw [u.second_iff, v.second_iff, hf]

/-! ## Relations between two possibly different rotation centres

Here `paired r s` is the half turn obtained by applying first the rotation
with offset `r`, then the one with offset `s`.
-/

def unquarter (t p : Cell) : Cell := (p.2 - t.2, t.1 - p.1)

@[simp] theorem quarter_unquarter (t p : Cell) : quarter t (unquarter t p) = p := by
  apply Prod.ext <;> dsimp [quarter, unquarter] <;> omega

@[simp] theorem unquarter_quarter (t p : Cell) : unquarter t (quarter t p) = p := by
  apply Prod.ext <;> dsimp [quarter, unquarter] <;> omega

def paired (r s p : Cell) : Cell := quarter s (quarter r p)

@[simp] theorem paired_twice (r s p : Cell) : paired r s (paired r s p) = p := by
  apply Prod.ext <;> dsimp [paired, quarter] <;> omega

theorem quarter_paired (r s p : Cell) : quarter r (paired r s p) = unquarter s p := by
  apply Prod.ext <;> dsimp [paired, quarter, unquarter] <;> omega

theorem paired_unquarter (r s p : Cell) : paired r s (unquarter r p) = quarter s p := by
  simp [paired]

namespace Split
variable {S : Finset Cell} (s : Split S)

theorem pred_mem {p : Cell} (h : p ∈ s.second) : unquarter s.shift p ∈ s.first := by
  obtain ⟨q, hq, rfl⟩ := s.mem_second.mp h
  simpa using hq

theorem second_of_pred {p : Cell} (h : unquarter s.shift p ∈ s.first) : p ∈ s.second := by
  simpa using s.quarter_mem h

theorem first_of_pred_on_board {p : Cell} (hp : p ∈ S) (hq : quarter s.shift p ∈ S) :
    p ∈ s.first := s.first_iff.mpr ⟨hp,hq⟩

theorem of_first {p : Cell} (hp : p ∈ s.first) : p ∈ S := s.mem_board.mpr (.inl hp)
theorem of_second {p : Cell} (hp : p ∈ s.second) : p ∈ S := s.mem_board.mpr (.inr hp)

theorem equal_sizes : s.first.card = s.second.card := by
  rw [← s.rotated, Finset.card_image_of_injective _ (quarter_injective s.shift)]

theorem board_size : S.card = s.first.card + s.first.card := by
  calc
    S.card = (s.first ∪ s.second).card := congrArg Finset.card s.cover.symm
    _ = _ := (Finset.card_union_of_disjoint s.apart).trans (by rw [s.equal_sizes])

end Split

variable {S : Finset Cell}

theorem common_size (u v : Split S) : u.first.card = v.first.card := by
  have := u.board_size
  have := v.board_size
  omega

private theorem same_of_first_in (u v : Split S) (h : u.first ⊆ v.first) : SamePartition u v := by
  have he := Finset.eq_of_subset_of_card_le h (common_size u v).ge
  left
  refine ⟨he, ?_⟩
  ext p
  rw [u.second_iff, v.second_iff, he]

private theorem swapped_of_first_in (u v : Split S) (h : u.first ⊆ v.second) : SamePartition u v := by
  have he := Finset.eq_of_subset_of_card_le h ((common_size u v).trans v.equal_sizes).ge
  right
  refine ⟨he, ?_⟩
  ext p
  rw [u.second_iff, he, v.second_iff]
  constructor
  · rintro ⟨hm, hn⟩
    by_contra hf
    exact hn ⟨hm, hf⟩
  · exact fun hf => ⟨v.of_first hf, fun hn => hn.2 hf⟩

theorem four_intersections (u v : Split S) (h : ¬ SamePartition u v) :
    (u.first ∩ v.first).Nonempty ∧ (u.first ∩ v.second).Nonempty ∧
    (u.second ∩ v.first).Nonempty ∧ (u.second ∩ v.second).Nonempty := by
  classical
  have hs : ¬ SamePartition v u := by
    rintro (⟨a,b⟩ | ⟨a,b⟩)
    · exact h (.inl ⟨a.symm,b.symm⟩)
    · exact h (.inr ⟨b.symm,a.symm⟩)
  have fst (a b : Split S) (hn : ¬ SamePartition a b) : (a.first ∩ b.first).Nonempty := by
    by_contra hh
    apply hn
    apply swapped_of_first_in
    intro p hp
    exact b.second_iff.mpr ⟨a.of_first hp, fun hb => hh ⟨p, Finset.mem_inter.mpr ⟨hp,hb⟩⟩⟩
  have mix (a b : Split S) (hn : ¬ SamePartition a b) : (a.first ∩ b.second).Nonempty := by
    by_contra hh
    apply hn
    apply same_of_first_in
    intro p hp
    exact (b.mem_board.mp (a.of_first hp)).resolve_right
      (fun hb => hh ⟨p, Finset.mem_inter.mpr ⟨hp,hb⟩⟩)
  refine ⟨fst u v h, mix u v h, ?_, ?_⟩
  · simpa only [Finset.inter_comm v.first u.second] using mix v u hs
  · by_contra hh
    apply hs
    apply swapped_of_first_in
    have hss : u.second ⊆ v.first := by
      intro p hp
      exact (v.mem_board.mp (u.of_second hp)).resolve_right
        (fun hb => hh ⟨p, Finset.mem_inter.mpr ⟨hp,hb⟩⟩)
    exact (Finset.eq_of_subset_of_card_le hss
      ((u.equal_sizes.symm.trans (common_size u v)).ge)).symm.subset

/-- The common cells whose half-turn partner is also in the first piece of
the first split and the second piece of the second split (the set K). -/
def core (u v : Split S) : Finset Cell :=
  (u.first ∩ v.second).filter fun p => paired u.shift v.shift p ∈ u.first ∩ v.second

theorem mem_core (u v : Split S) (p : Cell) : p ∈ core u v ↔
    (p ∈ u.first ∧ p ∈ v.second) ∧
    (paired u.shift v.shift p ∈ u.first ∧ paired u.shift v.shift p ∈ v.second) := by
  simp [core]

theorem paired_mem_core (u v : Split S) (p : Cell) :
    paired u.shift v.shift p ∈ core u v ↔ p ∈ core u v := by
  simp only [mem_core, paired_twice, and_comm]

private theorem second_of_first_pair (u v : Split S) {p : Cell}
    (hp : p ∈ u.first) (hh : paired u.shift v.shift p ∈ u.first) : p ∈ v.second := by
  apply v.second_iff.mpr
  refine ⟨u.of_first hp, ?_⟩
  intro hf
  have hm := u.of_second (u.quarter_mem hh)
  rw [quarter_paired] at hm
  have bad := v.half_not_board hm
  exact bad (by simpa [half] using v.of_second (v.quarter_mem hf))

private theorem first_of_second_pair (u v : Split S) {p : Cell}
    (hp : p ∈ v.second) (hh : paired u.shift v.shift p ∈ v.second) : p ∈ u.first := by
  have q := v.of_first (v.pred_mem hh)
  apply u.first_iff.mpr
  exact ⟨v.of_second hp, by simpa [paired] using q⟩

theorem core_first (u v : Split S) (p : Cell) :
    p ∈ core u v ↔ p ∈ u.first ∧ paired u.shift v.shift p ∈ u.first := by
  rw [mem_core]
  constructor
  · exact fun h => ⟨h.1.1, h.2.1⟩
  · rintro ⟨a,b⟩
    exact ⟨⟨a,second_of_first_pair u v a b⟩,
      ⟨b,second_of_first_pair u v b (by simpa using a)⟩⟩

theorem core_second (u v : Split S) (p : Cell) :
    p ∈ core u v ↔ p ∈ v.second ∧ paired u.shift v.shift p ∈ v.second := by
  rw [mem_core]
  constructor
  · exact fun h => ⟨h.1.2, h.2.2⟩
  · rintro ⟨a,b⟩
    exact ⟨⟨first_of_second_pair u v a b, a⟩,
      ⟨first_of_second_pair u v b (by simpa using a), b⟩⟩

theorem quarter_core (u v : Split S) {p : Cell} (hp : p ∈ core u v) :
    quarter u.shift p ∈ u.second ∩ v.first := by
  have hu := (core_first u v p).mp hp
  have hv := (core_second u v p).mp hp
  refine Finset.mem_inter.mpr ⟨u.quarter_mem hu.1, ?_⟩
  simpa [paired] using v.pred_mem hv.2

/-- The four allowed immediate neighbours of cells outside the core and
its rotated image. -/
theorem outside_core_first (u v : Split S) {p : Cell}
    (hp : p ∈ u.first ∩ v.second) (hn : p ∉ core u v) :
    quarter u.shift p ∈ u.second ∩ v.second ∧ unquarter v.shift p ∈ u.first ∩ v.first := by
  obtain ⟨ha,hd⟩ := Finset.mem_inter.mp hp
  have hb := u.quarter_mem ha
  have hc := v.pred_mem hd
  constructor
  · refine Finset.mem_inter.mpr ⟨hb, v.second_iff.mpr ⟨u.of_second hb, ?_⟩⟩
    intro hf
    exact hn ((core_second u v p).mpr ⟨hd, v.quarter_mem hf⟩)
  · refine Finset.mem_inter.mpr ⟨?_, hc⟩
    apply (u.mem_board.mp (v.of_first hc)).resolve_right
    intro he
    have hh := u.pred_mem he
    rw [← quarter_paired u.shift v.shift p, unquarter_quarter] at hh
    exact hn ((core_first u v p).mpr ⟨ha, hh⟩)

theorem outside_core_second (u v : Split S) {p : Cell}
    (hp : p ∈ u.second ∩ v.first) (hn : unquarter u.shift p ∉ core u v) :
    unquarter u.shift p ∈ u.first ∩ v.first ∧ quarter v.shift p ∈ u.second ∩ v.second := by
  obtain ⟨hb,hc⟩ := Finset.mem_inter.mp hp
  have ha := u.pred_mem hb
  have hd := v.quarter_mem hc
  constructor
  · refine Finset.mem_inter.mpr ⟨ha, (v.mem_board.mp (u.of_first ha)).resolve_right ?_⟩
    intro he
    exact hn ((core_second u v _).mpr ⟨he, by simpa [paired] using hd⟩)
  · refine Finset.mem_inter.mpr ⟨u.second_iff.mpr ⟨v.of_second hd, ?_⟩, hd⟩
    intro he
    exact hn ((core_first u v _).mpr ⟨ha, by simpa [paired] using he⟩)

/-! ## Parallel projections for a pair of centres

The coordinate system below uses integers even when the line joining the
centres is oblique or a centre has half-integral coordinates. Multiplying
coordinates by a common positive scale has no effect on extreme points.
-/

def axisX (r s p : Cell) : ℤ :=
  (2*p.1 - (twiceCenter r).1) * (s.1-r.1) +
  (2*p.2 - (twiceCenter r).2) * (s.2-r.2)

def axisY (r s p : Cell) : ℤ :=
  (2*p.2 - (twiceCenter r).2) * (s.1-r.1) -
  (2*p.1 - (twiceCenter r).1) * (s.2-r.2)

def separation (r s : Cell) : ℤ := 2 * ((s.1-r.1)^2 + (s.2-r.2)^2)

theorem separation_pos {r s : Cell} (h : r ≠ s) : 0 < separation r s := by
  have hn : s.1 - r.1 ≠ 0 ∨ s.2 - r.2 ≠ 0 := by
    by_contra! hn
    exact h (Prod.ext (by omega) (by omega))
  unfold separation
  rcases hn with hx | hy
  · nlinarith [sq_pos_of_ne_zero hx, sq_nonneg (s.2 - r.2)]
  · nlinarith [sq_pos_of_ne_zero hy, sq_nonneg (s.1 - r.1)]

@[simp] theorem axisX_quarter_left (r s p : Cell) :
    axisX r s (quarter r p) = -axisY r s p := by
  dsimp [axisX, axisY, twiceCenter, quarter]; ring

@[simp] theorem axisY_quarter_left (r s p : Cell) :
    axisY r s (quarter r p) = axisX r s p := by
  dsimp [axisX, axisY, twiceCenter, quarter]; ring

@[simp] theorem axisX_quarter_right (r s p : Cell) :
    axisX r s (quarter s p) = separation r s - axisY r s p := by
  dsimp [axisX, axisY, separation, twiceCenter, quarter]; ring

@[simp] theorem axisY_quarter_right (r s p : Cell) :
    axisY r s (quarter s p) = axisX r s p := by
  dsimp [axisX, axisY, twiceCenter, quarter]; ring

/-- Number of cells with prescribed projection; the integer type permits
differences of counts. -/
def slice (E : Finset Cell) (f : Cell → ℤ) (n : ℤ) : ℤ :=
  ((E.filter fun p => f p = n).card : ℤ)

theorem slice_union {A B : Finset Cell} (h : Disjoint A B) (f : Cell → ℤ) (n : ℤ) :
    slice (A ∪ B) f n = slice A f n + slice B f n := by
  simp only [slice, Finset.filter_union,
    Finset.card_union_of_disjoint (Finset.disjoint_filter_filter h), Int.natCast_add]

theorem slice_image (A : Finset Cell) (g : Cell → Cell) (hinj : Function.Injective g)
    (f k : Cell → ℤ) (n m : ℤ) (h : ∀ p, f (g p) = n ↔ k p = m) :
    slice (A.image g) f n = slice A k m := by
  simp only [slice, Finset.filter_image, Finset.card_image_of_injective _ hinj]
  congr 2
  ext p
  simp only [Finset.mem_filter, h]

theorem slice_ne_zero (A : Finset Cell) (f : Cell → ℤ) (n : ℤ) :
    slice A f n ≠ 0 ↔ n ∈ A.image f := by
  simp [slice]

private theorem slice_difference (w : Split S) (X Y : Cell → ℤ) (k n : ℤ)
    (hx : ∀ p, X (quarter w.shift p) = k - Y p)
    (hy : ∀ p, Y (quarter w.shift p) = X p) :
    slice S X n - slice S Y n = slice w.first Y (k-n) - slice w.first Y n := by
  have cover (f : Cell → ℤ) : slice S f n = slice w.first f n + slice w.second f n :=
    (congrArg (fun E => slice E f n) w.cover.symm).trans (slice_union w.apart f n)
  have x : slice w.second X n = slice w.first Y (k-n) := by
    rw [← w.rotated]
    exact slice_image _ _ (quarter_injective _) _ _ _ _ (fun p => by rw [hx]; omega)
  have y : slice w.second Y n = slice w.first X n := by
    rw [← w.rotated]
    exact slice_image _ _ (quarter_injective _) _ _ _ _ (fun p => by rw [hy])
  rw [cover X, cover Y, x, y]
  omega

/-- When two centres differ, projecting the board onto the two distinguished
perpendicular axes gives *the same number of cells at every coordinate*. -/
theorem equal_projections (u v : Split S) (h : u.shift ≠ v.shift) (n : ℤ) :
    slice S (axisX u.shift v.shift) n = slice S (axisY u.shift v.shift) n := by
  classical
  let X := axisX u.shift v.shift
  let Y := axisY u.shift v.shift
  let a := separation u.shift v.shift
  let D (n : ℤ) := slice S X n - slice S Y n
  have d₀ (t : ℤ) : D t = slice u.first Y (0-t) - slice u.first Y t :=
    slice_difference u X Y 0 t (fun p => by simp [X,Y]) (fun p => by simp [X,Y])
  have d₁ (t : ℤ) : D t = slice v.first Y (a-t) - slice v.first Y t :=
    slice_difference v X Y a t (fun p => by simp [X,Y,a]) (fun p => by simp [X,Y])
  have refl₀ (t : ℤ) : D (-t) = -D t := by
    rw [d₀ (-t), d₀ t]; simp
  have refl₁ (t : ℤ) : D (a-t) = -D t := by
    rw [d₁ (a-t), d₁ t, sub_sub_cancel]; omega
  have periodic (t : ℤ) : D (t+a) = D t := by
    calc
      D (t+a) = D (a - -t) := by rw [show t + a = a - -t by omega]
      _ = D t := by rw [refl₁, refl₀, neg_neg]
  let T := (S.image X ∪ S.image Y).filter fun t => D t ≠ 0
  have mem (t : ℤ) : t ∈ T ↔ D t ≠ 0 := by
    constructor
    · exact fun ht => (Finset.mem_filter.mp ht).2
    · intro ht
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_union.mpr ?_,ht⟩
      by_cases hx : slice S X t = 0
      · right
        apply (slice_ne_zero ..).mp
        intro hy
        exact ht (by simp [D, hx, hy])
      · exact .inl ((slice_ne_zero ..).mp hx)
  by_contra hn
  have hn' : D n ≠ 0 := sub_ne_zero.mpr hn
  have hT : T.Nonempty := ⟨n,(mem n).mpr hn'⟩
  let m := T.max' hT
  have hm := (mem m).mp (T.max'_mem hT)
  have hnext : m+a ∈ T := (mem _).mpr (by rwa [periodic])
  have bound : m+a ≤ m := T.le_max' _ hnext
  have positive : 0 < a := separation_pos h
  omega

theorem equal_projected_coordinates (u v : Split S) (h : u.shift ≠ v.shift) :
    S.image (axisX u.shift v.shift) = S.image (axisY u.shift v.shift) := by
  ext n
  rw [← slice_ne_zero, ← slice_ne_zero, equal_projections u v h]

/-! ## Crossing of paths in a supporting square -/

abbrev Point := ℝ × ℝ

def point (p : Cell) : Point := (p.1,p.2)

/-- The points and unit edges of a piece drawn in the plane. -/
def drawing (A : Finset Cell) (pos : Cell → Point) : Set Point :=
  {z | ∃ a ∈ A, ∃ b ∈ A, (a = b ∨ Adjacent a b) ∧ z ∈ segment ℝ (pos a) (pos b)}

private theorem vertex_in_draw {A : Finset Cell} (pos : Cell → Point) {p : Cell} (hp : p ∈ A) :
    pos p ∈ drawing A pos := ⟨p,hp,p,hp,.inl rfl, left_mem_segment ..⟩

theorem Walk.joined_in_drawing {A : Finset Cell} {p q : Cell} (w : Walk A p q)
    (pos : Cell → Point) : JoinedIn (drawing A pos) (pos p) (pos q) := by
  induction w with
  | nil hp => exact JoinedIn.refl (vertex_in_draw pos hp)
  | @snoc a b w e hb ih =>
    exact ih.trans (JoinedIn.of_segment_subset (fun _ hz => ⟨a,w.end_mem,b,hb,.inr e,hz⟩))

private theorem floor_step (x y : ℤ) (h₁ : x-1 ≤ y) (h₂ : y ≤ x+1)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
    ⌊a*x+b*y⌋ = x ∨ ⌊a*x+b*y⌋ = y := by
  have bounds (i j : ℤ) (le : i ≤ j) (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u+v=1) :
      i ≤ ⌊u*i+v*j⌋ ∧ ⌊u*i+v*j⌋ ≤ j := by
    have h : (i:ℝ) ≤ j := by exact_mod_cast le
    have hl : (i:ℝ) ≤ u*i+v*j := by
      calc
        _ = u*i+v*i := by rw [← add_mul, hs, one_mul]
        _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left h hv) _
    have hr : u*i+v*j ≤ (j:ℝ) := by
      calc
        _ ≤ u*j+v*j := add_le_add_left (mul_le_mul_of_nonneg_left h hu) _
        _ = _ := by rw [← add_mul, hs, one_mul]
    exact ⟨by simpa using Int.floor_mono hl, by simpa using Int.floor_mono hr⟩
  by_cases h : x ≤ y
  · have := bounds x y h a b ha hb hab
    omega
  · have hh := bounds y x (by omega) b a hb ha (by linarith)
    rw [add_comm (b * (y:ℝ))] at hh
    omega

private theorem floor_on_edge {x y : Cell} (e : x = y ∨ Adjacent x y)
    {z : Point} (hz : z ∈ segment ℝ (point x) (point y)) :
    (⌊z.1⌋,⌊z.2⌋) = x ∨ (⌊z.1⌋,⌊z.2⌋) = y := by
  obtain ⟨a,b,ha,hb,hab,rfl⟩ := hz
  have same (i : ℤ) : ⌊a*(i:ℝ)+b*i⌋ = i := by rw [← add_mul,hab,one_mul,Int.floor_intCast]
  rcases x with ⟨x₁,x₂⟩
  rcases e with rfl | (rfl | rfl | rfl | rfl) <;>
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      point, same, Prod.mk.injEq, true_and, and_true, or_self] <;>
    exact floor_step _ _ (by omega) (by omega) a b ha hb hab

theorem drawing_disjoint {A B : Finset Cell} (h : Disjoint A B) :
    Disjoint (drawing A point) (drawing B point) := by
  have cell {E : Finset Cell} {z : Point} (hz : z ∈ drawing E point) : (⌊z.1⌋,⌊z.2⌋) ∈ E := by
    obtain ⟨a,ha,b,hb,e,hs⟩ := hz
    rcases floor_on_edge e hs with eq | eq
    · rwa [eq]
    · rwa [eq]
  exact Set.disjoint_left.mpr (fun _ ha hb => Finset.disjoint_left.mp h (cell ha) (cell hb))

private def chart (r s : Cell) (z : Point) : Point :=
  ((2*z.1-(twiceCenter r).1)*((s.1-r.1:ℤ):ℝ)+(2*z.2-(twiceCenter r).2)*((s.2-r.2:ℤ):ℝ),
   (2*z.2-(twiceCenter r).2)*((s.1-r.1:ℤ):ℝ)-(2*z.1-(twiceCenter r).1)*((s.2-r.2:ℤ):ℝ))

private theorem chart_inj {r s : Cell} (hr : r ≠ s) : Function.Injective (chart r s) := by
  rintro ⟨x,y⟩ ⟨v,w⟩ h
  let a : ℝ := ((s.1-r.1:ℤ):ℝ)
  let b : ℝ := ((s.2-r.2:ℤ):ℝ)
  have hp : 0 < 2*(a^2+b^2) := by
    dsimp only [a,b]
    have hint := separation_pos hr
    unfold separation at hint
    exact_mod_cast hint
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  change (2*x-_)*a+(2*y-_)*b = (2*v-_)*a+(2*w-_)*b at hx
  change (2*y-_)*a-(2*x-_)*b = (2*w-_)*a-(2*v-_)*b at hy
  have h₁ : 2*(a^2+b^2)*(x-v) = 0 := by linear_combination a*hx-b*hy
  have h₂ : 2*(a^2+b^2)*(y-w) = 0 := by linear_combination b*hx+a*hy
  exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp h₁).resolve_left hp.ne'))
    (sub_eq_zero.mp ((mul_eq_zero.mp h₂).resolve_left hp.ne'))

def projected (r s p : Cell) : Point := (axisX r s p, axisY r s p)

private theorem chart_point (r s p : Cell) : chart r s (point p) = projected r s p := by
  ext <;> simp [chart, point, projected, axisX, axisY]

private theorem chart_draw (r s : Cell) (A : Finset Cell) :
    drawing A (projected r s) ⊆ chart r s '' drawing A point := by
  rintro z ⟨x,hx,y,hy,e,a,b,ha,hb,hab,rfl⟩
  refine ⟨a • point x + b • point y, ⟨x,hx,y,hy,e,a,b,ha,hb,hab,rfl⟩,?_⟩
  rw [← chart_point, ← chart_point, show a = 1-b by linarith]
  ext <;> simp [chart, point] <;> ring

theorem projected_disjoint {r s : Cell} (hr : r ≠ s) {A B : Finset Cell} (hd : Disjoint A B) :
    Disjoint (drawing A (projected r s)) (drawing B (projected r s)) := by
  apply Set.disjoint_left.mpr
  intro z ha hb
  obtain ⟨p,hp,rfl⟩ := chart_draw r s A ha
  obtain ⟨q,hq,eq⟩ := chart_draw r s B hb
  exact Set.disjoint_left.mp (drawing_disjoint hd) hp ((chart_inj hr eq) ▸ hq)

def box (l u : ℝ) : Set Point := Set.Icc (l,l) (u,u)

private theorem box_convex (l u : ℝ) : Convex ℝ (box l u) := convex_Icc _ _

theorem drawing_in_box {A : Finset Cell} {l u : ℝ} {pos : Cell → Point}
    (h : ∀ p ∈ A, pos p ∈ box l u) : drawing A pos ⊆ box l u := by
  rintro _ ⟨a,ha,b,hb,_,hz⟩
  exact (box_convex l u).segment_subset (h a ha) (h b hb) hz

namespace LatticeCrossing

/-- A finite two-dimensional intermediate-value argument. Horizontal
increments of X are counted only at vertices marked by Y. On each small
square one of the two markings is constant, so the increments around its
boundary cancel. The prescribed four sides give a total of one instead. -/
private theorem impossible_grid (N : ℕ) (X Y : ℕ → ℕ → ℤ)
    (left : ∀ j≤N, X 0 j=0) (right : ∀ j≤N, X N j=1)
    (bottom : ∀ i≤N, Y i 0=1) (top : ∀ i≤N, Y i N=0)
    (square : ∀ i<N, ∀ j<N,
      (X (i+1) j=X i j ∧ X i (j+1)=X i j ∧ X (i+1) (j+1)=X i j) ∨
      (Y (i+1) j=Y i j ∧ Y i (j+1)=Y i j ∧ Y (i+1) (j+1)=Y i j)) : False := by
  let h (i j : ℕ) := Y i j*(X (i+1) j-X i j)
  let v (i j : ℕ) := Y i j*(X i (j+1)-X i j)
  have face (i j : ℕ) (a : i<N) (b : j<N) : h i j+v (i+1) j=v i j+h i (j+1) := by
    rcases square i a j b with ⟨a,b,c⟩|⟨a,b,_⟩
    · simp [h,v,a,b,c]
    · dsimp [h,v]; rw [a,b]; ring
  let row (j n : ℕ) := ∑ i ∈ Finset.range n, h i j
  have succ (j n : ℕ) : row j (n+1)=row j n+h n j := Finset.sum_range_succ ..
  have stripe (j : ℕ) (b : j<N) (n : ℕ) (a : n≤N) :
      row j n+v n j=v 0 j+row (j+1) n := by
    induction n with
    | zero => simp [row]
    | succ n ih =>
      have f := face n j (by omega) b
      have e := ih (by omega)
      rw [succ,succ]; omega
  have same (j : ℕ) (b : j≤N) : row j N=row 0 N := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have eq := stripe j (by omega) N le_rfl
      have vl : v 0 j=0 := by simp [v,left _ (by omega),left _ (by omega : j≤N)]
      have vr : v N j=0 := by simp [v,right _ (by omega),right _ (by omega : j≤N)]
      rw [vl,vr,add_zero,zero_add] at eq
      exact eq.symm.trans (ih (by omega))
  have sumBottom (n : ℕ) (hn : n≤N) : row 0 n=X n 0-X 0 0 := by
    induction n with
    | zero => simp [row]
    | succ n ih =>
      rw [succ,ih (by omega)]; dsimp only [h]; rw [bottom n (by omega),one_mul]; omega
  have sumTop : row N N=0 := by
    apply Finset.sum_eq_zero; intro i hi
    simp [h,top i (Finset.mem_range.mp hi).le]
  have eq := same N le_rfl
  rw [sumTop,sumBottom N le_rfl,right 0 (Nat.zero_le N),left 0 (Nat.zero_le N)] at eq
  omega

private noncomputable def flag (z : ℝ) (tie : Bool) : ℤ := if 0<z ∨ (z=0 ∧ tie=true) then 1 else 0

private theorem same_flag {e u v : ℝ} (pos : 0<e) (big : e≤|u|) (near : |u-v|<e) (b c : Bool) :
    flag v c=flag u b := by
  rw [abs_lt] at near
  rcases le_total 0 u with plus|minus
  · rw [abs_of_nonneg plus] at big
    simp [flag,show 0<v by linarith,show 0<u by linarith]
  · rw [abs_of_nonpos minus] at big
    have hv : v<0 := by linarith
    have hu : u<0 := by linarith
    simp [flag,not_lt.mpr hv.le,not_lt.mpr hu.le,hv.ne,hu.ne]

private noncomputable def tick (N : ℕ) (i : ℕ) : unitInterval :=
  ⟨(min i (N+1) : ℕ)/(N+1:ℝ),by
    constructor
    · positivity
    · apply (div_le_one (by positivity : (0:ℝ)<(N:ℝ)+1)).mpr
      exact_mod_cast min_le_right i (N+1)⟩

private theorem tick_eq (N i : ℕ) (h : i≤N+1) : (tick N i : ℝ)=i/(N+1:ℝ) := by simp [tick,min_eq_left h]
private theorem tick_zero (N : ℕ) : tick N 0=0 := by apply Subtype.ext; simp [tick]
private theorem tick_end (N : ℕ) : tick N (N+1)=1 := by apply Subtype.ext; simp [tick]; positivity
private theorem tick_dist (N i a : ℕ) (hi : i<N+1) (ha : a=i ∨ a=i+1) :
    dist (tick N i) (tick N a)≤1/(N+1:ℝ) := by
  rw [Subtype.dist_eq,Real.dist_eq,tick_eq N i hi.le,tick_eq N a (by rcases ha with rfl|rfl <;> omega),← sub_div,abs_div,
    abs_of_pos (by positivity : (0:ℝ)<(N:ℝ)+1)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rcases ha with rfl|rfl <;> simp

/-- A continuous map of a square with opposite weak signs on its opposite
faces has a zero. The proof uses compactness and the finite square identity
above. Values on the axes can be marked either way, including at corners. -/
theorem square_zero (f : unitInterval × unitInterval → ℝ × ℝ) (cont : Continuous f)
    (left : ∀ t, (f (0,t)).1≤0) (right : ∀ t, 0≤(f (1,t)).1)
    (bottom : ∀ t, 0≤(f (t,0)).2) (top : ∀ t, (f (t,1)).2≤0) :
    ∃ a, f a=0 := by
  classical
  by_contra! none
  obtain ⟨z,_,least⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty cont.norm.continuousOn
  let ε := ‖f z‖
  have pos : 0<ε := norm_pos_iff.mpr (none z)
  obtain ⟨δ,hd,uniform⟩ := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous cont) ε pos
  obtain ⟨N,mesh⟩ := exists_nat_one_div_lt hd
  let F (i j : ℕ) := f (tick N i,tick N j)
  let X (i j : ℕ) := flag (F i j).1 (decide (i=N+1))
  let Y (i j : ℕ) := flag (F i j).2 (decide (j=0))
  apply impossible_grid (N+1) X Y
  · intro j _; simp [X,F,tick_zero,flag,not_lt.mpr (left (tick N j))]
  · intro j _
    have h := right (tick N j)
    rcases h.eq_or_lt with eq|gt
    · simp [X,F,tick_end,flag,← eq]
    · simp [X,F,tick_end,flag,gt]
  · intro i _
    have h := bottom (tick N i)
    rcases h.eq_or_lt with eq|gt
    · simp [Y,F,tick_zero,flag,← eq]
    · simp [Y,F,tick_zero,flag,gt]
  · intro i _; simp [Y,F,tick_end,flag,not_lt.mpr (top (tick N i))]
  · intro i hi j hj
    have near (a b : ℕ) (ha : a=i ∨ a=i+1) (hb : b=j ∨ b=j+1) :
        |(F i j).1-(F a b).1|<ε ∧ |(F i j).2-(F a b).2|<ε := by
      have close : dist (tick N i,tick N j) (tick N a,tick N b)<δ :=
        (max_le (tick_dist N i a hi ha) (tick_dist N j b hj hb)).trans_lt mesh
      exact max_lt_iff.mp (by simpa only [F,Prod.dist_eq,Real.dist_eq] using uniform close)
    have bound : ε ≤ max |(F i j).1| |(F i j).2| := least (Set.mem_univ (tick N i,tick N j))
    rcases le_max_iff.mp bound with h|h
    · left
      exact ⟨same_flag pos h (near _ _ (.inr rfl) (.inl rfl)).1 _ _,
        same_flag pos h (near _ _ (.inl rfl) (.inr rfl)).1 _ _,
        same_flag pos h (near _ _ (.inr rfl) (.inr rfl)).1 _ _⟩
    · right
      exact ⟨same_flag pos h (near _ _ (.inr rfl) (.inl rfl)).2 _ _,
        same_flag pos h (near _ _ (.inl rfl) (.inr rfl)).2 _ _,
        same_flag pos h (near _ _ (.inr rfl) (.inr rfl)).2 _ _⟩

end LatticeCrossing

/-- Two joined sets crossing a square between opposite sides intersect. -/
theorem opposite_sides_meet {A B : Set Point} {l u : ℝ} (_le : l ≤ u)
    (hA : A ⊆ box l u) (hB : B ⊆ box l u) {p q v w : Point}
    (α : JoinedIn A p q) (β : JoinedIn B v w)
    (hp : p.1=l) (hq : q.1=u) (hv : v.2=l) (hw : w.2=u) : ¬ Disjoint A B := by
  obtain ⟨f,hf⟩ := α
  obtain ⟨g,hg⟩ := β
  let delta (z : unitInterval × unitInterval) : Point := f z.1-g z.2
  have cont : Continuous delta := (f.continuous.comp continuous_fst).sub (g.continuous.comp continuous_snd)
  obtain ⟨⟨s,t⟩,hit⟩ := LatticeCrossing.square_zero delta cont
    (fun t => by change (f 0).1-(g t).1≤0; rw [f.source,hp]; exact sub_nonpos.mpr (hB (hg t)).1.1)
    (fun t => by change 0≤(f 1).1-(g t).1; rw [f.target,hq]; exact sub_nonneg.mpr (hB (hg t)).2.1)
    (fun t => by change 0≤(f t).2-(g 0).2; rw [g.source,hv]; exact sub_nonneg.mpr (hA (hf t)).1.2)
    (fun t => by change (f t).2-(g 1).2≤0; rw [g.target,hw]; exact sub_nonpos.mpr (hA (hf t)).2.2)
  have eq : f s=g t := sub_eq_zero.mp hit
  exact fun apart => Set.disjoint_left.mp apart (hf s) (eq ▸ hg t)

private def rect (x₁ y₁ x₂ y₂ : ℝ) : Set Point := Set.Icc (x₁,y₁) (x₂,y₂)

private theorem in_rect {x y x₁ y₁ x₂ y₂ : ℝ} :
    (x,y) ∈ rect x₁ y₁ x₂ y₂ ↔ (x₁ ≤ x ∧ y₁ ≤ y) ∧ (x ≤ x₂ ∧ y ≤ y₂) := Iff.rfl

private theorem rect_join {x₁ y₁ x₂ y₂ : ℝ} {p q : Point}
    (hp : p ∈ rect x₁ y₁ x₂ y₂) (hq : q ∈ rect x₁ y₁ x₂ y₂) :
    JoinedIn (rect x₁ y₁ x₂ y₂) p q :=
  JoinedIn.of_segment_subset ((convex_Icc (𝕜 := ℝ) _ _).segment_subset hp hq)

/-- Endpoints in alternating order on the top and right sides of a square.
Short extensions outside the square reduce this to opposite-side crossing.
The paths can revisit the boundary, including a corner. -/
theorem top_right_meet {A B : Set Point} {l u x X y Y : ℝ}
    (hA : A ⊆ box l u) (hB : B ⊆ box l u) (hx : x < X) (hy : y < Y)
    (α : JoinedIn A (x,u) (u,Y)) (β : JoinedIn B (u,y) (X,u)) : ¬ Disjoint A B := by
  intro hd
  have as₁ := hA α.source_mem
  have as₂ := hA α.target_mem
  have bs₁ := hB β.source_mem
  have bs₂ := hB β.target_mem
  change (_ ≤ _ ∧ _ ≤ _) ∧ (_ ≤ _ ∧ _ ≤ _) at as₁ as₂ bs₁ bs₂
  let At := rect (l-2) (u+1) x (u+1)
  let Av := rect x u x (u+1)
  let Ar := rect u Y (u+2) Y
  let Bb := rect (u+1) (l-2) (u+1) y
  let Bh := rect u y (u+1) y
  let Bt := rect X u X (u+2)
  let AA := A ∪ At ∪ Av ∪ Ar
  let BB := B ∪ Bb ∪ Bh ∪ Bt
  have inclA : A ⊆ AA := by intro z h; exact .inl (.inl (.inl h))
  have inclB : B ⊆ BB := by intro z h; exact .inl (.inl (.inl h))
  have jA : JoinedIn AA (l-2,u+1) (u+2,Y) := by
    have a₁ : JoinedIn At (l-2,u+1) (x,u+1) := rect_join (by simp [in_rect]; grind)
      (by simp [in_rect]; grind)
    have a₂ : JoinedIn Av (x,u+1) (x,u) := rect_join (by simp [in_rect]) (by simp [in_rect])
    have a₃ : JoinedIn Ar (u,Y) (u+2,Y) := rect_join (by simp [in_rect]) (by simp [in_rect])
    exact ((a₁.mono (fun _ h => .inl (.inl (.inr h)))).trans
      (a₂.mono (fun _ h => .inl (.inr h)))).trans
      ((α.mono inclA).trans (a₃.mono (fun _ h => .inr h)))
  have jB : JoinedIn BB (u+1,l-2) (X,u+2) := by
    have b₁ : JoinedIn Bb (u+1,l-2) (u+1,y) := rect_join (by simp [in_rect]; grind)
      (by simp [in_rect]; grind)
    have b₂ : JoinedIn Bh (u+1,y) (u,y) := rect_join (by simp [in_rect]) (by simp [in_rect])
    have b₃ : JoinedIn Bt (X,u) (X,u+2) := rect_join (by simp [in_rect]) (by simp [in_rect])
    exact ((b₁.mono (fun _ h => .inl (.inl (.inr h)))).trans
      (b₂.mono (fun _ h => .inl (.inr h)))).trans
      ((β.mono inclB).trans (b₃.mono (fun _ h => .inr h)))
  have boxA : AA ⊆ box (l-2) (u+2) := by
    rintro ⟨s,t⟩ (((ha|h)|h)|h)
    · have := hA ha
      change (_ ≤ _ ∧ _ ≤ _) ∧ (_ ≤ _ ∧ _ ≤ _) at this ⊢
      grind
    all_goals
      change (_ ≤ _ ∧ _ ≤ _) ∧ (_ ≤ _ ∧ _ ≤ _) at h ⊢
      grind
  have boxB : BB ⊆ box (l-2) (u+2) := by
    rintro ⟨s,t⟩ (((hb|h)|h)|h)
    · have := hB hb
      change (_ ≤ _ ∧ _ ≤ _) ∧ (_ ≤ _ ∧ _ ≤ _) at this ⊢
      grind
    all_goals
      change (_ ≤ _ ∧ _ ≤ _) ∧ (_ ≤ _ ∧ _ ≤ _) at h ⊢
      grind
  apply opposite_sides_meet (by grind) boxA boxB jA jB rfl rfl rfl rfl
  apply Set.disjoint_left.mpr
  rintro ⟨s,t⟩ ha hb
  have inA (h : (s,t) ∈ A) :
      ((l ≤ s ∧ l ≤ t) ∧ (s ≤ u ∧ t ≤ u)) ∧ ¬(s=u ∧ t=y) ∧ ¬(s=X ∧ t=u) := by
    refine ⟨hA h, ?_, ?_⟩ <;> rintro ⟨rfl,rfl⟩
    · exact Set.disjoint_left.mp hd h β.source_mem
    · exact Set.disjoint_left.mp hd h β.target_mem
  have inB (h : (s,t) ∈ B) :
      ((l ≤ s ∧ l ≤ t) ∧ (s ≤ u ∧ t ≤ u)) ∧ ¬(s=x ∧ t=u) ∧ ¬(s=u ∧ t=Y) := by
    refine ⟨hB h, ?_, ?_⟩ <;> rintro ⟨rfl,rfl⟩
    · exact Set.disjoint_left.mp hd α.source_mem h
    · exact Set.disjoint_left.mp hd α.target_mem h
  have corner : X ≠ u ∨ Y ≠ u := by
    by_contra! h
    obtain ⟨rfl,rfl⟩ := h
    exact Set.disjoint_left.mp hd α.target_mem β.target_mem
  have noAB : (s,t) ∈ A → (s,t) ∈ B → False := fun h k => Set.disjoint_left.mp hd h k
  simp only [AA, BB, At, Av, Ar, Bb, Bh, Bt, Set.mem_union, in_rect] at ha hb
  grind

/-! ## Cells outside the common half-turn pairs -/

def remainder (u v : Split S) := (u.first ∩ v.second) \ core u v

theorem core_swap_image (u v : Split S) :
    (core u v).image (quarter u.shift) = core v u := by
  ext p
  rw [Finset.mem_image]
  constructor
  · rintro ⟨q,hq,rfl⟩
    have h := (core_first u v q).mp hq
    exact (core_second v u _).mpr ⟨u.quarter_mem h.1, u.quarter_mem h.2⟩
  · intro h
    obtain ⟨hp,hh⟩ := (core_second v u p).mp h
    refine ⟨unquarter u.shift p, (core_first u v _).mpr ⟨u.pred_mem hp, ?_⟩, by simp⟩
    simpa [paired] using u.pred_mem hh

private theorem slice_parts (u v : Split S) (f : Cell → ℤ) (n : ℤ) :
    slice u.first f n = slice (u.first ∩ v.first) f n + slice (u.first ∩ v.second) f n := by
  have eq : u.first = (u.first ∩ v.first) ∪ (u.first ∩ v.second) := by
    ext p
    simp only [Finset.mem_union, Finset.mem_inter]
    exact ⟨fun h => ((v.mem_board.mp (u.of_first h)).elim (fun hv => .inl ⟨h,hv⟩)
      (fun hv => .inr ⟨h,hv⟩)), fun h => h.elim And.left And.left⟩
  have hd : Disjoint (u.first ∩ v.first) (u.first ∩ v.second) :=
    v.apart.mono Finset.inter_subset_right Finset.inter_subset_right
  exact (congrArg (fun E => slice E f n) eq).trans (slice_union hd f n)

private theorem slice_parts_second (u v : Split S) (f : Cell → ℤ) (n : ℤ) :
    slice u.second f n = slice (v.first ∩ u.second) f n + slice (u.second ∩ v.second) f n := by
  have eq : u.second = (v.first ∩ u.second) ∪ (u.second ∩ v.second) := by
    ext p
    simp only [Finset.mem_union, Finset.mem_inter]
    exact ⟨fun h => ((v.mem_board.mp (u.of_second h)).elim (fun hv => .inl ⟨hv,h⟩)
      (fun hv => .inr ⟨h,hv⟩)), fun h => h.elim And.right And.left⟩
  exact (congrArg (fun E => slice E f n) eq).trans
    (slice_union (v.apart.mono Finset.inter_subset_left Finset.inter_subset_right) f n)

private theorem slice_cut (u v : Split S) (f : Cell → ℤ) (n : ℤ) :
    slice (u.first ∩ v.second) f n = slice (remainder u v) f n + slice (core u v) f n := by
  have sub : core u v ⊆ u.first ∩ v.second :=
    fun p h => Finset.mem_inter.mpr ((mem_core u v p).mp h).1
  exact (congrArg (fun E => slice E f n) (Finset.sdiff_union_of_subset sub).symm).trans
    (slice_union (Finset.disjoint_left.mpr (fun _ hp => (Finset.mem_sdiff.mp hp).2)) f n)

theorem remainder_balance (u v : Split S) (n : ℤ) :
    slice (remainder u v) (axisX u.shift v.shift) n + slice (remainder u v) (axisY u.shift v.shift) n =
    slice (remainder v u) (axisX u.shift v.shift) n + slice (remainder v u) (axisY u.shift v.shift) n := by
  let X := axisX u.shift v.shift
  let Y := axisY u.shift v.shift
  have link (w : Split S) (h : ∀ p, Y (quarter w.shift p) = X p) :
      slice w.second Y n = slice w.first X n := by
    rw [← w.rotated]
    exact slice_image _ _ (quarter_injective _) _ _ _ _ (fun p => by rw [h])
  have lu := link u (axisY_quarter_left u.shift v.shift)
  have lv := link v (axisY_quarter_right u.shift v.shift)
  rw [slice_parts_second u v Y n, slice_parts u v X n] at lu
  rw [slice_parts_second v u Y n, slice_parts v u X n, Finset.inter_comm v.first u.first,
    Finset.inter_comm v.second u.second] at lv
  have sym : (core u v).image (paired u.shift v.shift) = core u v := by
    ext p
    constructor
    · intro hp
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
      exact (paired_mem_core u v q).mpr hq
    · exact fun h => Finset.mem_image.mpr ⟨_,(paired_mem_core u v p).mpr h,paired_twice ..⟩
  have ih : Function.Injective (paired u.shift v.shift) :=
    (quarter_injective v.shift).comp (quarter_injective u.shift)
  have reflect : slice (core u v) Y n = slice (core u v) Y (-n) := by
    calc
      _ = slice ((core u v).image (paired u.shift v.shift)) Y n := by rw [sym]
      _ = _ := slice_image _ _ ih _ _ _ _ (fun p => by dsimp [Y,paired]; simp; omega)
  have kx : slice (core v u) X n = slice (core u v) Y (-n) := by
    rw [← core_swap_image u v]
    exact slice_image _ _ (quarter_injective _) _ _ _ _ (fun p => by dsimp [X,Y]; simp; omega)
  have ky : slice (core v u) Y n = slice (core u v) X n := by
    rw [← core_swap_image u v]
    exact slice_image _ _ (quarter_injective _) _ _ _ _ (fun p => by simp [X,Y])
  have s₁ := slice_cut u v X n
  have s₂ := slice_cut u v Y n
  have s₃ := slice_cut v u X n
  have s₄ := slice_cut v u Y n
  change slice _ X n + slice _ Y n = slice _ X n + slice _ Y n
  omega

private theorem inv_x₀ (r s p : Cell) : axisX r s (unquarter r p) = axisY r s p := by
  simpa only [quarter_unquarter] using (axisY_quarter_left r s (unquarter r p)).symm

private theorem inv_x₁ (r s p : Cell) : axisX r s (unquarter s p) = axisY r s p := by
  simpa only [quarter_unquarter] using (axisY_quarter_right r s (unquarter s p)).symm

private theorem inv_y₀ (r s p : Cell) : axisY r s (unquarter r p) = -axisX r s p := by
  have := axisX_quarter_left r s (unquarter r p)
  rw [quarter_unquarter] at this
  omega

private theorem inv_y₁ (r s p : Cell) : axisY r s (unquarter s p) = separation r s - axisX r s p := by
  have := axisX_quarter_right r s (unquarter s p)
  rw [quarter_unquarter] at this
  omega

/-- A cell in the first remainder forces another cell directly above it,
and a cell in the second remainder forces one directly to its right. -/
theorem remainder_translates (u v : Split S) :
    (∀ p ∈ remainder u v, ∃ q ∈ v.first, axisX u.shift v.shift q = axisX u.shift v.shift p ∧
      axisY u.shift v.shift q = axisY u.shift v.shift p + separation u.shift v.shift) ∧
    (∀ p ∈ remainder v u, ∃ q ∈ v.second, axisX u.shift v.shift q = axisX u.shift v.shift p +
      separation u.shift v.shift ∧ axisY u.shift v.shift q = axisY u.shift v.shift p) := by
  constructor <;> intro p hp
  · obtain ⟨h,hn⟩ := Finset.mem_sdiff.mp hp
    have hr := Finset.mem_inter.mp (outside_core_first u v h hn).1
    exact ⟨_,v.pred_mem hr.2, by simp [inv_x₁], by rw [inv_y₁,axisX_quarter_left]; omega⟩
  · obtain ⟨h,hn⟩ := Finset.mem_sdiff.mp hp
    have hr := Finset.mem_inter.mp (outside_core_first v u h hn).2
    exact ⟨_,v.quarter_mem hr.1, by rw [axisX_quarter_right,inv_y₀]; omega, by simp [inv_x₀]⟩

/-- Neither remainder can touch the top or right support line. Both splits
and the common square are allowed to have arbitrary orientation in the grid. -/
theorem no_remainder_on_upper_sides (u v : Split S) (hr : u.shift ≠ v.shift) (m M : ℤ)
    (bound : ∀ p ∈ S, m ≤ axisX u.shift v.shift p ∧ axisX u.shift v.shift p ≤ M ∧
                      m ≤ axisY u.shift v.shift p ∧ axisY u.shift v.shift p ≤ M) :
    ∀ p ∈ remainder u v ∪ remainder v u,
      axisX u.shift v.shift p < M ∧ axisY u.shift v.shift p < M := by
  let X := axisX u.shift v.shift
  let Y := axisY u.shift v.shift
  let a := separation u.shift v.shift
  let pos := projected u.shift v.shift
  have ha : 0 < a := separation_pos hr
  have move := remainder_translates u v
  have first (w t : Split S) {p : Cell} (h : p ∈ remainder w t) : p ∈ w.first ∧ p ∈ t.second :=
    Finset.mem_inter.mp (Finset.mem_sdiff.mp h).1
  have missTop {p : Cell} (h : p ∈ remainder u v) : Y p < M := by
    obtain ⟨q,hq,_,eq⟩ := move.1 p h
    have lim := (bound q (v.of_first hq)).2.2.2
    change Y q = Y p + a at eq
    change Y q ≤ M at lim
    omega
  have missRight {p : Cell} (h : p ∈ remainder v u) : X p < M := by
    obtain ⟨q,hq,eq,_⟩ := move.2 p h
    have lim := (bound q (v.of_second hq)).2.1
    change X q = X p + a at eq
    change X q ≤ M at lim
    omega
  have emptyTop : slice (remainder u v) Y M = 0 := by
    by_contra hn
    obtain ⟨p,hp,eq⟩ := Finset.mem_image.mp ((slice_ne_zero ..).mp hn)
    exact (missTop hp).ne eq
  have emptyRight : slice (remainder v u) X M = 0 := by
    by_contra hn
    obtain ⟨p,hp,eq⟩ := Finset.mem_image.mp ((slice_ne_zero ..).mp hn)
    exact (missRight hp).ne eq
  have same : slice (remainder u v) X M = slice (remainder v u) Y M := by
    have h := remainder_balance u v M
    change slice _ X M + slice _ Y M = slice _ X M + slice _ Y M at h
    omega
  have boxAll {A : Finset Cell} (sub : A ⊆ S) : drawing A pos ⊆ box m M := by
    apply drawing_in_box
    intro p hp
    obtain ⟨h₁,h₂,h₃,h₄⟩ := bound p (sub hp)
    change ((m:ℝ) ≤ (X p:ℝ) ∧ (m:ℝ) ≤ (Y p:ℝ)) ∧ ((X p:ℝ) ≤ M ∧ (Y p:ℝ) ≤ M)
    exact_mod_cast (show (m ≤ X p ∧ m ≤ Y p) ∧ (X p ≤ M ∧ Y p ≤ M) from ⟨⟨h₁,h₃⟩, h₂,h₄⟩)
  have zero : slice (remainder u v) X M = 0 := by
    by_contra hn
    obtain ⟨p,hp,px⟩ := Finset.mem_image.mp ((slice_ne_zero ..).mp hn)
    have hn' : slice (remainder v u) Y M ≠ 0 := same ▸ hn
    obtain ⟨q,hq,qy⟩ := Finset.mem_image.mp ((slice_ne_zero ..).mp hn')
    obtain ⟨p',hp',px',py'⟩ := move.1 p hp
    obtain ⟨q',hq',qx',qy'⟩ := move.2 q hq
    change X p' = X p at px'
    change Y p' = Y p + a at py'
    change X q' = X q + a at qx'
    change Y q' = Y q at qy'
    obtain ⟨wa⟩ := v.connected_first q (first v u hq).1 p' hp'
    obtain ⟨wb⟩ := v.connected_second p (first u v hp).2 q' hq'
    have ja := wa.joined_in_drawing pos
    have jb := wb.joined_in_drawing pos
    change JoinedIn _ ((X q:ℝ),(Y q:ℝ)) ((X p':ℝ),(Y p':ℝ)) at ja
    change JoinedIn _ ((X p:ℝ),(Y p:ℝ)) ((X q':ℝ),(Y q':ℝ)) at jb
    rw [qy,px',px] at ja
    rw [px,qy',qy] at jb
    have ix : X q < X q' := by omega
    have iy : Y p < Y p' := by omega
    exact top_right_meet (boxAll (fun _ => v.of_first)) (boxAll (fun _ => v.of_second))
      (Int.cast_lt.mpr ix) (Int.cast_lt.mpr iy) ja jb (projected_disjoint hr v.apart)
  intro p hp
  rcases Finset.mem_union.mp hp with h | h
  · refine ⟨lt_of_le_of_ne (bound p (u.of_first (first u v h).1)).2.1 ?_,missTop h⟩
    intro eq
    exact ((slice_ne_zero ..).mpr (Finset.mem_image.mpr ⟨p,h,eq⟩)) zero
  · refine ⟨missRight h,lt_of_le_of_ne (bound p (v.of_first (first v u h).1)).2.2.2 ?_⟩
    intro eq
    exact ((slice_ne_zero ..).mpr (Finset.mem_image.mpr ⟨p,h,eq⟩)) (same ▸ zero)

theorem axisX_swap (r s p : Cell) :
    axisX s r p = ((s.1-r.1)^2 + (s.2-r.2)^2) - axisX r s p := by
  dsimp [axisX, twiceCenter]; ring

theorem axisY_swap (r s p : Cell) :
    axisY s r p = ((s.1-r.1)^2 + (s.2-r.2)^2) - axisY r s p := by
  dsimp [axisY, twiceCenter]; ring

theorem remainder_strictly_inside (u v : Split S) (hr : u.shift ≠ v.shift) (m M : ℤ)
    (bound : ∀ p ∈ S, m ≤ axisX u.shift v.shift p ∧ axisX u.shift v.shift p ≤ M ∧
                      m ≤ axisY u.shift v.shift p ∧ axisY u.shift v.shift p ≤ M)
    {p : Cell} (hp : p ∈ remainder u v ∪ remainder v u) :
    m < axisX u.shift v.shift p ∧ axisX u.shift v.shift p < M ∧
    m < axisY u.shift v.shift p ∧ axisY u.shift v.shift p < M := by
  let b := (v.shift.1-u.shift.1)^2 + (v.shift.2-u.shift.2)^2
  have hh := no_remainder_on_upper_sides u v hr m M bound p hp
  have bound' (q : Cell) (hq : q ∈ S) :
      b-M ≤ axisX v.shift u.shift q ∧ axisX v.shift u.shift q ≤ b-m ∧
      b-M ≤ axisY v.shift u.shift q ∧ axisY v.shift u.shift q ≤ b-m := by
    have := bound q hq
    rw [axisX_swap u.shift v.shift, axisY_swap u.shift v.shift]
    dsimp only [b]
    omega
  have hp' : p ∈ remainder v u ∪ remainder u v := by rwa [Finset.union_comm]
  have low := no_remainder_on_upper_sides v u hr.symm _ _ bound' p hp'
  rw [axisX_swap u.shift v.shift, axisY_swap u.shift v.shift] at low
  dsimp only [b] at low
  omega

/-! ## The four sides of the supporting square -/

/-- The two coordinates attain their common minimum and maximum, and every
cell is in between. All quantities are computed in the coordinate system for
the ordered pair of rotations. -/
structure Support (u v : Split S) (m M : ℤ) : Prop where
  bounds : ∀ p ∈ S, m ≤ axisX u.shift v.shift p ∧ axisX u.shift v.shift p ≤ M ∧
    m ≤ axisY u.shift v.shift p ∧ axisY u.shift v.shift p ≤ M
  left : ∃ p ∈ S, axisX u.shift v.shift p = m
  right : ∃ p ∈ S, axisX u.shift v.shift p = M
  bottom : ∃ p ∈ S, axisY u.shift v.shift p = m
  top : ∃ p ∈ S, axisY u.shift v.shift p = M

theorem support_exists (u v : Split S) (hr : u.shift ≠ v.shift) :
    ∃ m M : ℤ, Support u v m M := by
  let T := S.image (axisX u.shift v.shift)
  obtain ⟨p,hp⟩ := u.inhabited_first
  have ht : T.Nonempty := ⟨_,Finset.mem_image_of_mem _ (u.of_first hp)⟩
  have eq := equal_projected_coordinates u v hr
  refine ⟨T.min' ht,T.max' ht,?_⟩
  have memY {q : Cell} (hq : q ∈ S) : axisY u.shift v.shift q ∈ T := by
    change _ ∈ S.image (axisX u.shift v.shift)
    rw [eq]
    exact Finset.mem_image_of_mem _ hq
  have lower := T.min'_mem ht
  have upper := T.max'_mem ht
  refine ⟨?_,Finset.mem_image.mp lower,Finset.mem_image.mp upper,
    Finset.mem_image.mp (eq ▸ lower), Finset.mem_image.mp (eq ▸ upper)⟩
  intro q hq
  have hx : axisX u.shift v.shift q ∈ T := Finset.mem_image_of_mem _ hq
  exact ⟨T.min'_le _ hx, T.le_max' _ hx,T.min'_le _ (memY hq),T.le_max' _ (memY hq)⟩

def mirrorOffset (u v : Split S) : ℤ := (v.shift.1-u.shift.1)^2 + (v.shift.2-u.shift.2)^2

private theorem Support.swap {u v : Split S} {m M : ℤ} (h : Support u v m M) :
    Support v u (mirrorOffset u v - M) (mirrorOffset u v - m) := by
  constructor
  · intro q hq
    have := h.bounds q hq
    rw [axisX_swap u.shift v.shift, axisY_swap u.shift v.shift]
    unfold mirrorOffset
    omega
  · obtain ⟨p,hp,e⟩ := h.right
    exact ⟨p,hp,by rw [axisX_swap u.shift v.shift,e]; rfl⟩
  · obtain ⟨p,hp,e⟩ := h.left
    exact ⟨p,hp,by rw [axisX_swap u.shift v.shift,e]; rfl⟩
  · obtain ⟨p,hp,e⟩ := h.top
    exact ⟨p,hp,by rw [axisY_swap u.shift v.shift,e]; rfl⟩
  · obtain ⟨p,hp,e⟩ := h.bottom
    exact ⟨p,hp,by rw [axisY_swap u.shift v.shift,e]; rfl⟩

/-- Following the first rotation and the inverse of the second translates a
cell up one positive step. A nonempty finite column cannot be closed under
this operation. -/
private theorem no_closed_column (u v : Split S) (hr : u.shift ≠ v.shift)
    (t : ℤ) (P : Cell → Prop)
    (row : ∀ p ∈ u.first, axisX u.shift v.shift p = t → P p →
      quarter u.shift p ∈ v.second ∧ P (quarter u.shift p))
    (column : ∀ q ∈ v.second, axisY u.shift v.shift q = t → P q →
      unquarter v.shift q ∈ u.first ∧ P (unquarter v.shift q)) :
    ∀ p ∈ u.first, axisX u.shift v.shift p = t → ¬ P p := by
  classical
  let X := axisX u.shift v.shift
  let Y := axisY u.shift v.shift
  let T := (u.first.filter fun p => X p = t ∧ P p).image Y
  intro p hp hx hP
  have hm : Y p ∈ T := Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hp,hx,hP⟩)
  have non : T.Nonempty := ⟨_,hm⟩
  obtain ⟨z,hz,eq⟩ := Finset.mem_image.mp (T.max'_mem non)
  obtain ⟨h₁,h₂,h₃⟩ := Finset.mem_filter.mp hz
  obtain ⟨h₄,h₅⟩ := row z h₁ h₂ h₃
  obtain ⟨h₆,h₇⟩ := column _ h₄ (by simpa [X] using h₂) h₅
  let q := unquarter v.shift (quarter u.shift z)
  have xq : X q = t := by simpa [X,q,inv_x₁] using h₂
  have yq : Y q = Y z + separation u.shift v.shift := by
    dsimp [Y,q]; rw [inv_y₁,axisX_quarter_left]; omega
  have next : Y q ∈ T := Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨h₆,xq,h₇⟩)
  have upper := T.le_max' (Y q) next
  have positive := separation_pos hr
  omega

private theorem support_sum_nonneg (u v : Split S) (hr : u.shift ≠ v.shift)
    {m M : ℤ} (h : Support u v m M) : 0 ≤ m+M := by
  by_contra! neg
  have positive := separation_pos hr
  have first (p : Cell) (hp : p ∈ S) (x : axisX u.shift v.shift p = m) : p ∈ u.first := by
    apply (u.mem_board.mp hp).resolve_right
    intro hb
    have ub := (h.bounds _ (u.of_first (u.pred_mem hb))).2.2.2
    rw [inv_y₀,x] at ub
    omega
  have second (q : Cell) (hq : q ∈ S) (y : axisY u.shift v.shift q = m) : q ∈ v.second := by
    apply (v.mem_board.mp hq).resolve_left
    intro hf
    have ub := (h.bounds _ (v.of_second (v.quarter_mem hf))).2.1
    rw [axisX_quarter_right,y] at ub
    omega
  obtain ⟨p,hp,x⟩ := h.left
  apply no_closed_column u v hr m (fun _ => True) _ _ p (first p hp x) x trivial
  · intro z hz hx _
    exact ⟨second _ (u.of_second (u.quarter_mem hz)) (by simpa using hx), trivial⟩
  · intro z hz hy _
    exact ⟨first _ (v.of_first (v.pred_mem hz)) (by simpa [inv_x₁] using hy), trivial⟩

theorem support_sum_bounds (u v : Split S) (hr : u.shift ≠ v.shift)
    {m M : ℤ} (h : Support u v m M) : 0 ≤ m+M ∧ m+M ≤ separation u.shift v.shift := by
  refine ⟨support_sum_nonneg u v hr h,?_⟩
  have := support_sum_nonneg v u hr.symm h.swap
  unfold mirrorOffset at this
  unfold separation
  omega

private def residual (u v : Split S) (p : Cell) : Prop := p ∉ core u v ∧ p ∉ core v u

private theorem residual_comm (u v : Split S) (p : Cell) : residual u v p ↔ residual v u p :=
  and_comm

private theorem residual_quarter (u v : Split S) {p : Cell} (hp : p ∈ u.first) :
    residual u v (quarter u.shift p) ↔ residual u v p := by
  have no₁ : p ∉ core v u := fun h => Finset.disjoint_left.mp u.apart hp ((core_second v u p).mp h).1
  have no₂ : quarter u.shift p ∉ core u v := fun h =>
    Finset.disjoint_left.mp u.apart ((core_first u v _).mp h).1 (u.quarter_mem hp)
  unfold residual
  rw [← core_swap_image u v]
  simp only [Finset.mem_image]
  constructor
  · intro h
    exact ⟨fun hk => h.2 ⟨_,hk,rfl⟩,fun ⟨z,hz,e⟩ => no₁ (core_swap_image u v ▸ Finset.mem_image.mpr ⟨z,hz,e⟩)⟩
  · intro h
    exact ⟨no₂, fun ⟨z,hz,e⟩ => h.1 (quarter_injective u.shift e ▸ hz)⟩

private theorem residual_pred (u v : Split S) {p : Cell} (hp : p ∈ u.second) :
    residual u v (unquarter u.shift p) ↔ residual u v p := by
  simpa only [quarter_unquarter] using (residual_quarter u v (u.pred_mem hp)).symm

private theorem agree_on_side (u v : Split S) (hr : u.shift ≠ v.shift)
    {m M : ℤ} (h : Support u v m M) {p : Cell}
    (side : axisX u.shift v.shift p = m ∨ axisX u.shift v.shift p = M ∨
            axisY u.shift v.shift p = m ∨ axisY u.shift v.shift p = M)
    (res : residual u v p) :
    (p ∈ u.first ↔ p ∈ v.first) ∧ (p ∈ u.second ↔ p ∈ v.second) := by
  have notMix : p ∉ remainder u v ∪ remainder v u := by
    intro hh
    have := remainder_strictly_inside u v hr m M h.bounds hh
    omega
  have n₁ : ¬ (p ∈ u.first ∧ p ∈ v.second) := fun ab => notMix (Finset.mem_union_left _
    (Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ab,res.1⟩))
  have n₂ : ¬ (p ∈ v.first ∧ p ∈ u.second) := fun ab => notMix (Finset.mem_union_right _
    (Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ab,res.2⟩))
  refine ⟨⟨fun ha => (v.mem_board.mp (u.of_first ha)).resolve_right (fun hd => n₁ ⟨ha,hd⟩),
    fun hc => (u.mem_board.mp (v.of_first hc)).resolve_right (fun hb => n₂ ⟨hc,hb⟩)⟩,
    fun hb => (v.mem_board.mp (u.of_second hb)).resolve_left (fun hc => n₂ ⟨hc,hb⟩),
    fun hd => (u.mem_board.mp (v.of_second hd)).resolve_left (fun ha => n₁ ⟨ha,hd⟩)⟩

private theorem no_residual_start (u v : Split S) (hr : u.shift ≠ v.shift)
    {m M : ℤ} (h : Support u v m M) (t : ℤ) (extreme : t=m ∨ t=M) :
    ∀ p ∈ u.first, axisX u.shift v.shift p = t → ¬ residual u v p := by
  apply no_closed_column u v hr t (residual u v)
  · intro p hp hx res
    have rs := (residual_quarter u v hp).mpr res
    have y : axisY u.shift v.shift (quarter u.shift p) = t := by simpa using hx
    have side : axisY u.shift v.shift (quarter u.shift p) = m ∨
        axisY u.shift v.shift (quarter u.shift p) = M := extreme.imp (y.trans ·) (y.trans ·)
    exact ⟨(agree_on_side u v hr h (.inr (.inr side)) rs).2.mp (u.quarter_mem hp),rs⟩
  · intro q hq hy res
    have rs := (residual_comm u v _).mpr ((residual_pred v u hq).mpr ((residual_comm u v _).mp res))
    have x : axisX u.shift v.shift (unquarter v.shift q) = t := by simpa [inv_x₁] using hy
    have side : axisX u.shift v.shift (unquarter v.shift q) = m ∨
        axisX u.shift v.shift (unquarter v.shift q) = M := extreme.imp (x.trans ·) (x.trans ·)
    exact ⟨(agree_on_side u v hr h (side.imp_right .inl) rs).1.mpr (v.pred_mem hq),rs⟩

private theorem no_residual_end (u v : Split S) (hr : u.shift ≠ v.shift)
    {m M : ℤ} (h : Support u v m M) (t : ℤ) (extreme : t=m ∨ t=M) {q : Cell}
    (hq : q ∈ u.second) (hy : axisY u.shift v.shift q = t) : ¬ residual u v q := by
  intro res
  exact no_residual_start u v hr h t extreme _ (u.pred_mem hq) (by simpa [inv_x₀] using hy)
    ((residual_pred u v hq).mpr res)

private theorem upper_residual_partner (u v : Split S) (hr : u.shift ≠ v.shift)
    {m M : ℤ} (h : Support u v m M) {p : Cell} (hp : p ∈ S) (res : residual u v p)
    (upper : axisX u.shift v.shift p = M ∨ axisY u.shift v.shift p = M) :
    m+M=0 ∧ ∃ q ∈ S, residual u v q ∧ (axisX u.shift v.shift q = m ∨ axisY u.shift v.shift q = m) := by
  have b := (support_sum_bounds u v hr h).1
  rcases upper with x | y
  · have hs := (u.mem_board.mp hp).resolve_left (fun ha =>
      no_residual_start u v hr h M (.inr rfl) p ha x res)
    have hh := u.of_first (u.pred_mem hs)
    have lo := (h.bounds _ hh).2.2.1
    rw [inv_y₀,x] at lo
    exact ⟨by omega,_,hh,(residual_pred u v hs).mpr res,.inr (by rw [inv_y₀,x]; omega)⟩
  · have hf := (u.mem_board.mp hp).resolve_right (fun hb =>
      no_residual_end u v hr h M (.inr rfl) hb y res)
    have hh := u.of_second (u.quarter_mem hf)
    have lo := (h.bounds _ hh).1
    rw [axisX_quarter_left,y] at lo
    exact ⟨by omega,_,hh,(residual_quarter u v hf).mpr res,.inl (by rw [axisX_quarter_left,y]; omega)⟩

private theorem no_residual_upper (u v : Split S) (hr : u.shift ≠ v.shift)
    {m M : ℤ} (h : Support u v m M) {p : Cell} (hp : p ∈ S)
    (e : axisX u.shift v.shift p = M ∨ axisY u.shift v.shift p = M) : ¬ residual u v p := by
  intro res
  obtain ⟨sum,q,hq,rq,lq⟩ := upper_residual_partner u v hr h hp res e
  have eq : axisX v.shift u.shift q = mirrorOffset u v - m ∨
            axisY v.shift u.shift q = mirrorOffset u v - m := by
    rw [axisX_swap u.shift v.shift,axisY_swap u.shift v.shift]
    unfold mirrorOffset
    omega
  have other := (upper_residual_partner v u hr.symm h.swap hq ((residual_comm u v q).mp rq) eq).1
  have sep := separation_pos hr
  unfold separation at sep
  unfold mirrorOffset at other
  omega

private theorem boundary_cases (u v : Split S) (hr : u.shift ≠ v.shift) {m M : ℤ} (h : Support u v m M)
    {p : Cell} (hp : p ∈ S) (e : axisX u.shift v.shift p = m ∨ axisX u.shift v.shift p = M ∨
      axisY u.shift v.shift p = m ∨ axisY u.shift v.shift p = M) : p ∈ core u v ∨ p ∈ core v u := by
  by_contra! both
  have res : residual u v p := both
  by_cases hi : axisX u.shift v.shift p = M ∨ axisY u.shift v.shift p = M
  · exact no_residual_upper u v hr h hp hi res
  · have lo : axisX v.shift u.shift p = mirrorOffset u v - m ∨
              axisY v.shift u.shift p = mirrorOffset u v - m := by
      rw [axisX_swap u.shift v.shift,axisY_swap u.shift v.shift]
      unfold mirrorOffset
      omega
    exact no_residual_upper v u hr.symm h.swap hp lo ((residual_comm u v p).mp res)

private theorem no_core_on_left (u v : Split S) {m M : ℤ} (h : Support u v m M)
    (hs : m+M < separation u.shift v.shift) {p : Cell} (hx : axisX u.shift v.shift p = m) :
    p ∉ core u v := by
  intro hk
  have hm := u.of_first ((core_first u v p).mp hk).2
  have high := (h.bounds _ hm).2.1
  simp only [paired,axisX_quarter_right,axisY_quarter_left,hx] at high
  omega

private theorem no_swapped_core_on_bottom (u v : Split S) {m M : ℤ} (h : Support u v m M)
    (hs : m+M < separation u.shift v.shift) {p : Cell} (hy : axisY u.shift v.shift p = m) :
    p ∉ core v u := by
  rw [← core_swap_image u v]
  intro hk
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hk
  exact no_core_on_left u v h hs (by simpa using hy) hq

private theorem support_sum_pos (u v : Split S) (hr : u.shift ≠ v.shift) {m M : ℤ}
    (h : Support u v m M) : 0 < m+M := by
  have nonneg := (support_sum_bounds u v hr h).1
  by_contra! neg
  have zero : m+M=0 := by omega
  have hs : m+M < separation u.shift v.shift := by rw [zero]; exact separation_pos hr
  obtain ⟨p,hp,py⟩ := h.bottom
  obtain ⟨q,hq,qx⟩ := h.left
  have kp := (boundary_cases u v hr h hp (.inr (.inr (.inl py)))).resolve_right
    (no_swapped_core_on_bottom u v h hs py)
  have kq := (boundary_cases u v hr h hq (.inl qx)).resolve_left (no_core_on_left u v h hs qx)
  let p' := paired u.shift v.shift p
  let q' := unquarter v.shift p'
  have kp' : p' ∈ core u v := (paired_mem_core u v p).mpr kp
  have y' : axisY u.shift v.shift p' = M := by simp [p',paired,py]; omega
  have kq' : q' ∈ core v u := by
    rw [← core_swap_image u v]
    refine Finset.mem_image.mpr ⟨p,kp,?_⟩
    simp [q',p',paired]
  have x' : axisX u.shift v.shift q' = M := by simpa [q',inv_x₁] using y'
  let pos := projected u.shift v.shift
  have bound {A : Finset Cell} (sub : A ⊆ S) : drawing A pos ⊆ box m M := by
    apply drawing_in_box
    intro c hc
    obtain ⟨a,b,c',d⟩ := h.bounds c (sub hc)
    change (_ ≤ _ ∧ _ ≤ _) ∧ (_ ≤ _ ∧ _ ≤ _)
    exact ⟨⟨Int.cast_le.mpr a,Int.cast_le.mpr c'⟩,Int.cast_le.mpr b,Int.cast_le.mpr d⟩
  obtain ⟨w₁⟩ := u.connected_second q ((core_second v u q).mp kq).1 q' ((core_second v u q').mp kq').1
  obtain ⟨w₂⟩ := u.connected_first p ((core_first u v p).mp kp).1 p' ((core_first u v p').mp kp').1
  have mm := (h.bounds p hp).2.2.2
  rw [py] at mm
  exact opposite_sides_meet (Int.cast_le.mpr mm) (bound (fun _ => u.of_second)) (bound (fun _ => u.of_first))
    (w₁.joined_in_drawing pos) (w₂.joined_in_drawing pos)
    (congrArg (fun n : ℤ => (n:ℝ)) qx) (congrArg (fun n : ℤ => (n:ℝ)) x')
    (congrArg (fun n : ℤ => (n:ℝ)) py) (congrArg (fun n : ℤ => (n:ℝ)) y')
    (projected_disjoint hr u.apart.symm)

theorem support_sum_strict (u v : Split S) (hr : u.shift ≠ v.shift) {m M : ℤ}
    (h : Support u v m M) : 0 < m+M ∧ m+M < separation u.shift v.shift := by
  have second := support_sum_pos v u hr.symm h.swap
  unfold mirrorOffset at second
  refine ⟨support_sum_pos u v hr h,?_⟩
  unfold separation
  omega

/-- The right and bottom edges contain only K; the left and top contain
only its rotated image. This holds for every pair of distinct centres. -/
theorem support_sides (u v : Split S) (hr : u.shift ≠ v.shift) {m M : ℤ} (h : Support u v m M)
    {p : Cell} (hp : p ∈ S) :
    ((axisX u.shift v.shift p = M ∨ axisY u.shift v.shift p = m) → p ∈ core u v) ∧
    ((axisX u.shift v.shift p = m ∨ axisY u.shift v.shift p = M) → p ∈ core v u) := by
  obtain ⟨pos,sep⟩ := support_sum_strict u v hr h
  constructor
  · rintro (x|y)
    · apply (boundary_cases u v hr h hp (.inr (.inl x))).resolve_right
      rw [← core_swap_image u v]
      intro hk
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hk
      have lo := (h.bounds q (u.of_first ((core_first u v q).mp hq).1)).2.2.1
      rw [axisX_quarter_left] at x
      omega
    · exact (boundary_cases u v hr h hp (.inr (.inr (.inl y)))).resolve_right
        (no_swapped_core_on_bottom u v h sep y)
  · rintro (x|y)
    · exact (boundary_cases u v hr h hp (.inl x)).resolve_left (no_core_on_left u v h sep x)
    · apply (boundary_cases u v hr h hp (.inr (.inr (.inr y)))).resolve_left
      intro hk
      have lo := (h.bounds _ (u.of_first ((core_first u v p).mp hk).2)).2.2.1
      simp only [paired,axisY_quarter_right,axisX_quarter_left,y] at lo
      omega

/-! ## Connected boards and the location of candidate centres -/

def Walk.weaken {A B : Finset Cell} {p q : Cell} (w : Walk A p q) (h : A ⊆ B) :
    Walk B p q :=
  match w with
  | .nil hp => .nil (h hp)
  | .snoc v e hr => .snoc (v.weaken h) e (h hr)

def Walk.append {A : Finset Cell} {p q r : Cell} (w : Walk A p q) (v : Walk A q r) :
    Walk A p r :=
  match v with
  | .nil _ => w
  | .snoc u e hr => .snoc (w.append u) e hr

/-- Any two different partitions force the whole board to be edge-connected. -/
theorem connected_of_different_partitions (u v : Split S) (hn : ¬SamePartition u v) : Connected S := by
  have overlap := four_intersections u v hn
  obtain ⟨a,ha⟩ := overlap.1
  obtain ⟨b,hb⟩ := overlap.2.2.1
  obtain ⟨ha₁,ha₂⟩ := Finset.mem_inter.mp ha
  obtain ⟨hb₁,hb₂⟩ := Finset.mem_inter.mp hb
  have bridge (p q : Cell) (hp : p ∈ u.first) (hq : q ∈ u.second) : Nonempty (Walk S p q) := by
    obtain ⟨w₁⟩ := u.connected_first p hp a ha₁
    obtain ⟨w₂⟩ := v.connected_first a ha₂ b hb₂
    obtain ⟨w₃⟩ := u.connected_second b hb₁ q hq
    exact ⟨((w₁.weaken (fun _ => u.of_first)).append (w₂.weaken (fun _ => v.of_first))).append
      (w₃.weaken (fun _ => u.of_second))⟩
  intro p hp q hq
  rcases u.mem_board.mp hp with p₁|p₂ <;> rcases u.mem_board.mp hq with q₁|q₂
  · exact (u.connected_first p p₁ q q₁).map (fun w => w.weaken (fun _ => u.of_first))
  · exact bridge p q p₁ q₂
  · obtain ⟨w₁⟩ := u.connected_second p p₂ b hb₁
    obtain ⟨w₂⟩ := v.connected_first b hb₂ a ha₂
    obtain ⟨w₃⟩ := u.connected_first a ha₁ q q₁
    exact ⟨((w₁.weaken (fun _ => u.of_second)).append (w₂.weaken (fun _ => v.of_first))).append
      (w₃.weaken (fun _ => u.of_first))⟩
  · exact (u.connected_second p p₂ q q₂).map (fun w => w.weaken (fun _ => u.of_second))

theorem uniqueness_disconnected (S : Finset Cell) (h : ¬Connected S) (u v : Split S) : SamePartition u v :=
  Classical.byContradiction fun hn => h (connected_of_different_partitions u v hn)

/-- Complex coordinate of a cell centre in the original grid. -/
def coordinate (p : Cell) : ℂ := (p.1 : ℂ) + (p.2 : ℂ) * Complex.I

theorem coordinate_injective : Function.Injective coordinate := by
  intro p q h
  have x := congrArg Complex.re h
  have y := congrArg Complex.im h
  simp [coordinate] at x y
  exact Prod.ext x y

/-- Twice the centre as a complex number. Integer multiples avoid fractions. -/
def center₂ (t : Cell) : ℂ := coordinate (twiceCenter t)

private theorem relative_quarter (t p : Cell) :
    2*coordinate (quarter t p) - center₂ t = Complex.I*(2*coordinate p - center₂ t) := by
  apply Complex.ext <;> simp [coordinate, center₂, quarter, twiceCenter, Complex.mul_re,
    Complex.mul_im] <;> ring

/-- The squares of the two radius vectors in every rotated pair cancel.
Consequently every possible centre solves one quadratic determined by S. -/
theorem second_moment_zero (u : Split S) : ∑ p ∈ S, (2*coordinate p-center₂ u.shift)^2 = 0 := by
  let f (p : Cell) := (2*coordinate p-center₂ u.shift)^2
  have neg (p : Cell) : f (quarter u.shift p) = -f p := by
    dsimp [f]
    rw [relative_quarter,mul_pow,Complex.I_sq,neg_one_mul]
  have second : ∑ p ∈ u.second, f p = -(∑ p ∈ u.first, f p) := by
    rw [← u.rotated, Finset.sum_image (quarter_injective _).injOn]
    simp only [neg,Finset.sum_neg_distrib]
  change ∑ p ∈ S, f p = 0
  calc
    _ = ∑ p ∈ u.first ∪ u.second, f p := congrArg (fun E : Finset Cell => ∑ p ∈ E, f p) u.cover.symm
    _ = 0 := by rw [Finset.sum_union u.apart,second,add_neg_cancel]

/-- For two distinct centres their midpoint is exactly the centroid of the
board. The factor 4 accounts for both doubled centres and the midpoint. -/
theorem centers_midpoint (u v : Split S) (hr : u.shift ≠ v.shift) :
    (S.card:ℂ)*(center₂ u.shift+center₂ v.shift) = 4*∑ p ∈ S, coordinate p := by
  let c := center₂ u.shift
  let d := center₂ v.shift
  have eq (p : Cell) : (2*coordinate p-c)^2 - (2*coordinate p-d)^2 =
      (c-d)*((c+d) - 4*coordinate p) := by ring
  have sum₀ : ∑ p ∈ S, ((2*coordinate p-c)^2 - (2*coordinate p-d)^2) = 0 := by
    rw [Finset.sum_sub_distrib,second_moment_zero u,second_moment_zero v,sub_zero]
  simp only [eq,← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul] at sum₀
  have neq : c ≠ d := fun h => hr (twiceCenter_injective (coordinate_injective h))
  exact sub_eq_zero.mp ((mul_eq_zero.mp sum₀).resolve_left (sub_ne_zero.mpr neq))

/-- On every finite board there are at most two possible rotation centres. -/
theorem at_most_two_centers (u v w : Split S) :
    u.shift = v.shift ∨ u.shift = w.shift ∨ v.shift = w.shift := by
  by_cases uv : u.shift = v.shift
  · exact .inl uv
  by_cases uw : u.shift = w.shift
  · exact .inr (.inl uw)
  have eq := (centers_midpoint u v uv).trans (centers_midpoint u w uw).symm
  obtain ⟨p,hp⟩ := u.inhabited_first
  have nz : (S.card:ℂ) ≠ 0 := by
    exact_mod_cast (Finset.card_ne_zero.mpr ⟨p,u.of_first hp⟩)
  exact .inr (.inr (twiceCenter_injective (coordinate_injective (add_left_cancel (mul_left_cancel₀ nz eq)))))

/-- Central symmetry of a single piece, with an arbitrary doubled centre. -/
def CentrallySymmetric (A : Finset Cell) : Prop :=
  ∃ k : Cell, A.image (fun p => (k.1-p.1,k.2-p.2)) = A

/-- If either half of an admissible dissection is centrally symmetric, the
entire (unordered) partition is unique, even among different centres. -/
theorem uniqueness_of_centrally_symmetric_first (u v : Split S) (sym : CentrallySymmetric u.first) :
    SamePartition u v := by
  obtain ⟨k,hk⟩ := sym
  let t : Cell := (k.1+u.shift.2,k.2-u.shift.1)
  have back : u.second.image (quarter t) = u.first := by
    rw [← u.rotated,Finset.image_image]
    have f : quarter t ∘ quarter u.shift = fun p => (k.1-p.1,k.2-p.2) := by
      funext p
      apply Prod.ext <;> dsimp [quarter,t] <;> omega
    rwa [f]
  let rev : Split S := {
    first := u.second, second := u.first, shift := t,
    inhabited_first := u.inhabited_second, inhabited_second := u.inhabited_first,
    connected_first := u.connected_second, connected_second := u.connected_first,
    apart := u.apart.symm, cover := (Finset.union_comm ..).trans u.cover, rotated := back }
  have neq : u.shift ≠ rev.shift := by
    intro eq
    have he := (uniqueness_same_center u rev (congrArg twiceCenter eq)).1
    change u.first = u.second at he
    obtain ⟨p,hp⟩ := u.inhabited_first
    exact Finset.disjoint_left.mp u.apart hp (he ▸ hp)
  rcases at_most_two_centers u rev v with e|e|e
  · exact (neq e).elim
  · exact .inl (uniqueness_same_center u v (congrArg twiceCenter e))
  · obtain ⟨h₁,h₂⟩ := uniqueness_same_center rev v (congrArg twiceCenter e)
    exact .inr ⟨h₂,h₁⟩

private theorem same_order_same_shift (u v : Split S) (hf : u.first = v.first)
    (hs : u.second = v.second) : u.shift = v.shift := by
  have q (t p : Cell) : coordinate (quarter t p) = coordinate t + Complex.I * coordinate p := by
    apply Complex.ext <;> simp [coordinate,quarter,Complex.mul_re,Complex.mul_im]
    ring
  have sum (w : Split S) : ∑ p ∈ w.second, coordinate p =
      (w.first.card:ℂ)*coordinate w.shift + Complex.I*∑ p ∈ w.first, coordinate p := by
    rw [← w.rotated,Finset.sum_image (quarter_injective _).injOn]
    simp only [q,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum]
  have hu := sum u
  rw [hf,hs,sum v] at hu
  have nz : (v.first.card:ℂ) ≠ 0 := by exact_mod_cast Finset.card_ne_zero.mpr v.inhabited_first
  exact coordinate_injective (mul_left_cancel₀ nz (add_right_cancel hu.symm))

/-- For distinct centres, agreement of the unordered partitions is equivalent
to central symmetry of the first piece. This isolates the remaining case. -/
theorem same_partition_iff_symmetric (u v : Split S) (hr : u.shift ≠ v.shift) :
    SamePartition u v ↔ CentrallySymmetric u.first := by
  constructor
  · rintro (⟨hf,hs⟩ | ⟨hf,hs⟩)
    · exact (hr (same_order_same_shift u v hf hs)).elim
    · refine ⟨(v.shift.1-u.shift.2,v.shift.2+u.shift.1),?_⟩
      have h : u.first.image (paired u.shift v.shift) = u.first := by
        calc
          _ = (u.first.image (quarter u.shift)).image (quarter v.shift) := (Finset.image_image ..).symm
          _ = _ := by rw [u.rotated,hs,v.rotated,hf]
      have eq : (fun p : Cell => ((v.shift.1-u.shift.2)-p.1,(v.shift.2+u.shift.1)-p.2)) =
          paired u.shift v.shift := by
        funext p
        apply Prod.ext <;> dsimp [paired,quarter] <;> omega
      rwa [eq]
  · exact uniqueness_of_centrally_symmetric_first u v

/-- Reduction of the original theorem, with no bound on the board or its holes. -/
theorem uniqueness_iff_distinct_centers_symmetric :
    Uniqueness ↔ ∀ (S : Finset Cell) (u v : Split S), u.shift ≠ v.shift → CentrallySymmetric u.first := by
  constructor
  · exact fun h S u v hr => (same_partition_iff_symmetric u v hr).mp (h S u v)
  · intro h S u v
    by_cases e : u.shift = v.shift
    · exact .inl (uniqueness_same_center u v (congrArg twiceCenter e))
    · exact (same_partition_iff_symmetric u v e).mpr (h S u v e)

/-! ## Empty cells accessible from infinity -/

def Walk.mapCells {A : Finset Cell} {p q : Cell} (w : Walk A p q) (f : Cell → Cell)
    (edges : ∀ a b, Adjacent a b → Adjacent (f a) (f b)) : Walk (A.image f) (f p) (f q) :=
  match w with
  | .nil hp => .nil (Finset.mem_image_of_mem f hp)
  | .snoc v e hr => .snoc (v.mapCells f edges) (edges _ _ e) (Finset.mem_image_of_mem f hr)

private theorem quarter_adj (t a b : Cell) (e : Adjacent a b) : Adjacent (quarter t a) (quarter t b) := by
  rcases e with rfl|rfl|rfl|rfl <;> simp [Adjacent,quarter] <;> omega

/-- An empty-cell path whose every vertex avoids the occupied board. -/
def EmptyReach (S : Finset Cell) (p q : Cell) : Prop :=
  ∃ U : Finset Cell, Disjoint U S ∧ Nonempty (Walk U p q)

/-- The empty component of p extends beyond every prescribed finite set. -/
def ExteriorCell (S : Finset Cell) (p : Cell) : Prop :=
  ∀ E : Finset Cell, ∃ q ∉ E, EmptyReach S p q

private theorem empty_refl {p : Cell} (hp : p ∉ S) : EmptyReach S p p := by
  exact ⟨{p},by simpa using hp,⟨.nil (Finset.mem_singleton_self p)⟩⟩

private theorem empty_snoc {p q r : Cell} (hq : EmptyReach S p q) (e : Adjacent q r) (hr : r ∉ S) :
    EmptyReach S p r := by
  obtain ⟨U,hd,⟨w⟩⟩ := hq
  exact ⟨insert r U, Finset.disjoint_insert_left.mpr ⟨hr,hd⟩,
    ⟨.snoc (w.weaken (Finset.subset_insert ..)) e (Finset.mem_insert_self ..)⟩⟩

private theorem empty_trans {p q r : Cell} (hp : EmptyReach S p q) (hq : EmptyReach S q r) : EmptyReach S p r := by
  obtain ⟨A,ha,⟨wa⟩⟩ := hp
  obtain ⟨B,hb,⟨wb⟩⟩ := hq
  exact ⟨A ∪ B,Finset.disjoint_union_left.mpr ⟨ha,hb⟩,
    ⟨(wa.weaken Finset.subset_union_left).append (wb.weaken Finset.subset_union_right)⟩⟩

private theorem exterior_of_reach {p q : Cell} (h : EmptyReach S p q) (hq : ExteriorCell S q) :
    ExteriorCell S p := by
  intro E
  obtain ⟨r,hr,w⟩ := hq E
  exact ⟨r,hr,empty_trans h w⟩

private theorem exterior_horizontal {z : Cell} (hz : z ∉ S) (d : ℤ) (dir : d=1 ∨ d= -1)
    (bound : ∀ p ∈ S, d*p.1 ≤ d*z.1) : ExteriorCell S z := by
  let ray (n : ℕ) : Cell := (z.1+d*n,z.2)
  have proj (n : ℕ) : d*(ray n).1 = d*z.1+n := by
    rcases dir with rfl|rfl <;> dsimp [ray] <;> ring
  have free (n : ℕ) : ray (n+1) ∉ S := by
    intro h
    have := bound _ h
    rw [proj] at this
    omega
  have reach (n : ℕ) : EmptyReach S z (ray n) := by
    induction n with
    | zero => simpa [ray] using empty_refl hz
    | succ n ih =>
      apply empty_snoc ih _ (free n)
      rcases dir with rfl|rfl <;> simp [Adjacent,ray] <;> omega
  intro E
  let T := (insert z E).image (fun p => d*p.1)
  have mem : d*z.1 ∈ T := Finset.mem_image_of_mem _ (Finset.mem_insert_self ..)
  let m := T.max' ⟨_,mem⟩
  have above : d*z.1 ≤ m := T.le_max' _ mem
  let n := (m-d*z.1+1).toNat
  refine ⟨ray n,?_,reach n⟩
  intro he
  have ht : d*(ray n).1 ∈ T := Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem he)
  have ub : d*(ray n).1 ≤ m := T.le_max' _ ht
  rw [proj] at ub
  dsimp only [n] at ub
  omega

/-- A half-turned copy of a connected board lies in the unbounded empty
component. Its horizontal width equals the original width. -/
theorem half_exterior (u : Split S) (connected : Connected S) {p : Cell} (hp : p ∈ S) :
    ExteriorCell S (half u.shift p) := by
  let f := half u.shift
  have edges (a b : Cell) (e : Adjacent a b) : Adjacent (f a) (f b) :=
    quarter_adj _ _ _ (quarter_adj _ _ _ e)
  have dis : Disjoint (S.image f) S := by
    apply Finset.disjoint_left.mpr
    intro x hx
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hx
    exact u.half_not_board hq
  have go (q : Cell) (hq : q ∈ S) : EmptyReach S (f p) (f q) := by
    obtain ⟨w⟩ := connected p hp q hq
    exact ⟨_,dis,⟨w.mapCells f edges⟩⟩
  let T := S.image Prod.fst
  have ht : T.Nonempty := ⟨_,Finset.mem_image_of_mem _ hp⟩
  obtain ⟨a,ha,ax⟩ := Finset.mem_image.mp (T.min'_mem ht)
  obtain ⟨b,hb,bx⟩ := Finset.mem_image.mp (T.max'_mem ht)
  have fx (w : Cell) : (f w).1 = u.shift.1-u.shift.2-w.1 := by dsimp [f,half,quarter]; omega
  by_cases lo : (f b).1 ≤ a.1
  · apply exterior_of_reach (go b hb)
    apply exterior_horizontal (u.half_not_board hb) (-1) (.inr rfl)
    intro q hq
    have hmin := T.min'_le q.1 (Finset.mem_image_of_mem _ hq)
    change (-1:ℤ)*q.1 ≤ -1*(f b).1
    omega
  · apply exterior_of_reach (go a ha)
    apply exterior_horizontal (u.half_not_board ha) 1 (.inl rfl)
    intro q hq
    have hmax := T.le_max' q.1 (Finset.mem_image_of_mem _ hq)
    change (1:ℤ)*q.1 ≤ 1*(f a).1
    rw [fx] at lo ⊢
    omega

/-- The transformed remainder is outside the original board and can reach
arbitrarily far through empty cells. -/
theorem remainder_partner_exterior (u v : Split S) (different : ¬SamePartition u v)
    {p : Cell} (hp : p ∈ remainder u v) : ExteriorCell S (paired u.shift v.shift p) := by
  obtain ⟨hm,hn⟩ := Finset.mem_sdiff.mp hp
  have hd := (Finset.mem_inter.mp (outside_core_first u v hm hn).1).2
  obtain ⟨q,hq,eq⟩ := v.mem_second.mp hd
  have he : paired u.shift v.shift p = half v.shift q := by rw [paired,half,eq]
  exact he ▸ half_exterior v (connected_of_different_partitions u v different) (v.of_first hq)

/-! ## Paths in perpendicular strips -/

private def clamp (K x : ℝ) := max (-K) (min K x)

private theorem clamp_between (K x : ℝ) (h : 0 ≤ K) : -K ≤ clamp K x ∧ clamp K x ≤ K := by
  unfold clamp
  constructor
  · exact le_max_left ..
  · exact max_le (by linarith) (min_le_left ..)

private theorem clamp_interior {K a b : ℝ} (lo : -K < b) (hi : b < K)
    (e : clamp K a = clamp K b) : a=b := by
  unfold clamp at e
  rw [min_eq_right hi.le,max_eq_right lo.le] at e
  by_cases h₁ : a ≤ -K
  · have he : min K a ≤ -K := (min_le_right _ _).trans h₁
    rw [max_eq_left he] at e
    linarith
  · by_cases h₂ : K ≤ a
    · rw [min_eq_left h₂, max_eq_right (by linarith)] at e
      linarith
    · rwa [min_eq_right (by linarith), max_eq_right (by linarith)] at e

/-- If two continuous paths run all the way across perpendicular strips,
their images intersect. Each path may extend arbitrarily far along its strip. -/
theorem strip_paths_meet {A B : Set Point} {p q v w : Point} {K : ℝ} (positive : 0 < K)
    (h : JoinedIn A p q) (g : JoinedIn B v w)
    (hA : ∀ a ∈ A, -K < a.2 ∧ a.2 < K) (hB : ∀ b ∈ B, -K < b.1 ∧ b.1 < K)
    (hp : p.1 ≤ -K) (hq : K ≤ q.1) (hv : v.2 ≤ -K) (hw : K ≤ w.2) : ¬ Disjoint A B := by
  let f (z : Point) : Point := (clamp K z.1,clamp K z.2)
  have cont : Continuous f := by dsimp [f,clamp]; fun_prop
  have bounds (E : Set Point) : f '' E ⊆ box (-K) K := by
    rintro _ ⟨z,_,rfl⟩
    have x := clamp_between K z.1 positive.le
    have y := clamp_between K z.2 positive.le
    exact ⟨⟨x.1,y.1⟩,x.2,y.2⟩
  have low (x : ℝ) (le : x ≤ -K) : clamp K x = -K := max_eq_left ((min_le_right ..).trans le)
  have high (x : ℝ) (le : K ≤ x) : clamp K x = K := by simp [clamp,min_eq_left le,
    max_eq_right (show -K ≤ K by linarith)]
  have meet := opposite_sides_meet (by linarith : -K ≤ K) (bounds A) (bounds B)
    (h.map cont.continuousOn) (g.map cont.continuousOn) (low _ hp) (high _ hq) (low _ hv) (high _ hw)
  obtain ⟨z,⟨a,ha,ea⟩,⟨b,hb,eb⟩⟩ := Set.not_disjoint_iff.mp meet
  have eq := ea.trans eb.symm
  have ab : a=b := Prod.ext
    (clamp_interior (hB b hb).1 (hB b hb).2 (congrArg Prod.fst eq))
    (clamp_interior (hA a ha).1 (hA a ha).2 (congrArg Prod.snd eq.symm)).symm
  exact fun dis => Set.disjoint_left.mp dis ha (ab ▸ hb)

/-- In doubled coordinates the displacement to a rotated lattice copy is
(2j−1, 2k+1).  Apart from the four nearest copies, its square lattice
misses the neighbouring unrotated centre displaced by (2,0). -/
theorem nonnearest_lattice_misses_neighbor (j k : ℤ)
    (far : ¬((j=0 ∨ j=1) ∧ (k=0 ∨ k= -1))) :
    ¬ ∃ m n : ℤ, m*(2*j-1) - n*(2*k+1) = 2 ∧ m*(2*k+1)+n*(2*j-1) = 0 := by
  rintro ⟨m,n,hx,hy⟩
  let x := 2*j-1
  let y := 2*k+1
  change m*x-n*y=2 at hx
  change m*y+n*x=0 at hy
  have norm : (m^2+n^2)*(x^2+y^2) = 4 := by
    calc
      _ = (m*x-n*y)^2 + (m*y+n*x)^2 := by ring
      _ = _ := by rw [hx,hy]; norm_num
  have large : x ≤ -3 ∨ 3 ≤ x ∨ y ≤ -3 ∨ 3 ≤ y := by dsimp [x,y]; omega
  have size (z : ℤ) (h : 3 ≤ z) : 9 ≤ z^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h)]
  have weight : 4 < x^2+y^2 := by
    rcases large with e|e|e|e
    · nlinarith [size (-x) (by omega), sq_nonneg y]
    · nlinarith [size x e, sq_nonneg y]
    · nlinarith [size (-y) (by omega), sq_nonneg x]
    · nlinarith [size y e, sq_nonneg x]
  have non : 0 < m^2+n^2 := by
    by_contra! bad
    have z : m^2+n^2=0 := by nlinarith [sq_nonneg m,sq_nonneg n]
    rw [z,zero_mul] at norm
    omega
  have hmul := mul_le_mul_of_nonneg_right (by omega : 1 ≤ m^2+n^2) (by omega : 0 ≤ x^2+y^2)
  omega

/-- Rotation through 90 degrees about an arbitrary point of the real plane,
in complex coordinates. -/
def geometricQuarter (c z : ℂ) : ℂ := c + Complex.I*(z-c)

theorem offset_of_geometric_pair (c : ℂ) (p q : Cell)
    (h : geometricQuarter c (coordinate p) = coordinate q) :
    ∃ t : Cell, 2*c = center₂ t ∧
      ∀ x : Cell, geometricQuarter c (coordinate x) = coordinate (quarter t x) := by
  let t : Cell := (q.1+p.2,q.2-p.1)
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp [geometricQuarter,coordinate,Complex.mul_re,Complex.mul_im] at hr hi
  refine ⟨t,?_,?_⟩
  · apply Complex.ext <;> simp [t,center₂,coordinate,twiceCenter,Complex.mul_re,Complex.mul_im] <;> linarith
  · intro x
    apply Complex.ext <;> simp [geometricQuarter,coordinate,t,quarter,Complex.mul_re,Complex.mul_im] <;> linarith

theorem geometric_of_offset (t p : Cell) :
    geometricQuarter (center₂ t / 2) (coordinate p) = coordinate (quarter t p) := by
  have h := relative_quarter t p
  unfold geometricQuarter
  linear_combination -(1/2 : ℂ)*h

/-- Equality with the geometric image quantifies over all real-plane points. -/
theorem geometric_image_iff_offset (A B : Finset Cell) (non : A.Nonempty) :
    (∃ c : ℂ, (fun x => geometricQuarter c (coordinate x)) '' (A : Set Cell) =
      coordinate '' (B : Set Cell)) ↔ ∃ t : Cell, A.image (quarter t) = B := by
  constructor
  · rintro ⟨c,h⟩
    obtain ⟨x,hx⟩ := non
    have imageMem : geometricQuarter c (coordinate x) ∈ coordinate '' (B : Set Cell) := by
      rw [← h]
      exact ⟨x,hx,rfl⟩
    obtain ⟨p,_,eq⟩ := imageMem
    obtain ⟨t,_,ht⟩ := offset_of_geometric_pair c x p eq.symm
    refine ⟨t,?_⟩
    ext q
    rw [Finset.mem_image]
    constructor
    · rintro ⟨w,hw,rfl⟩
      have hm : coordinate (quarter t w) ∈ coordinate '' (B : Set Cell) := by
        rw [← h,← ht]
        exact ⟨w,hw,rfl⟩
      obtain ⟨z,hz,ez⟩ := hm
      exact coordinate_injective ez ▸ hz
    · intro hq
      have hm : coordinate q ∈ (fun w => geometricQuarter c (coordinate w)) '' (A : Set Cell) := by
        rw [h]
        exact ⟨q,hq,rfl⟩
      obtain ⟨w,hw,we⟩ := hm
      exact ⟨w,hw,coordinate_injective ((ht w).symm.trans we)⟩
  · rintro ⟨t,rfl⟩
    refine ⟨center₂ t / 2,?_⟩
    rw [Finset.coe_image,Set.image_image]
    simp only [geometric_of_offset]

/-! ## Euclidean separation at a first contact -/

/-- Use the Euclidean distance squared on the cartesian product. Its default
norm in Lean is the maximum norm, so we give the formula explicitly. -/
def distSquared (p q : Point) : ℝ := (p.1-q.1)^2 + (p.2-q.2)^2

private theorem contact_antipodal {a b z : Point} {r : ℝ}
    (ha : distSquared a z ≤ r^2) (hb : distSquared b z ≤ r^2)
    (hab : (2*r)^2 ≤ distSquared a b) :
    a.1+b.1 = 2*z.1 ∧ a.2+b.2 = 2*z.2 := by
  dsimp [distSquared] at ha hb hab
  have eq : (a.1+b.1-2*z.1)^2 + (a.2+b.2-2*z.2)^2 ≤ 0 := by linarith
  have ex : (a.1+b.1-2*z.1)^2 = 0 := by nlinarith [sq_nonneg (a.1+b.1-2*z.1),sq_nonneg (a.2+b.2-2*z.2)]
  have ey : (a.2+b.2-2*z.2)^2 = 0 := by nlinarith [sq_nonneg (a.2+b.2-2*z.2)]
  exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp ex),sub_eq_zero.mp (sq_eq_zero_iff.mp ey)⟩

/-- Three cores at pairwise distance at least 2r cannot meet the same
closed ball of radius r. This applies even to nonsmooth polygonal cores. -/
theorem no_triple_contact {A B C : Set Point} {r : ℝ} (pos : 0 < r)
    (ab : ∀ a ∈ A, ∀ b ∈ B, (2*r)^2 ≤ distSquared a b)
    (ac : ∀ a ∈ A, ∀ c ∈ C, (2*r)^2 ≤ distSquared a c)
    (bc : ∀ b ∈ B, ∀ c ∈ C, (2*r)^2 ≤ distSquared b c)
    (z : Point) (ha : ∃ a ∈ A, distSquared a z ≤ r^2)
    (hb : ∃ b ∈ B, distSquared b z ≤ r^2) : ¬ ∃ c ∈ C, distSquared c z ≤ r^2 := by
  obtain ⟨a,ha,az⟩ := ha
  obtain ⟨b,hb,bz⟩ := hb
  rintro ⟨c,hc,cz⟩
  have h := contact_antipodal az bz (ab a ha b hb)
  have k := contact_antipodal az cz (ac a ha c hc)
  have e : b=c := Prod.ext (by linarith [h.1,k.1]) (by linarith [h.2,k.2])
  have d := bc b hb c hc
  rw [e] at d
  simp [distSquared] at d
  linarith

/-- At the first contact scale it suffices to find a parameter at which
the minimum distance has the prescribed value. The compact parameter space
can index both points of two paths and a finite set of nearby copies. -/
theorem exists_contact_level {T K : Type*} [TopologicalSpace T] [PreconnectedSpace T]
    [TopologicalSpace K] [CompactSpace K] [Nonempty K]
    (d : T → K → ℝ) (cont : Continuous (Function.uncurry d)) (start finish : T) (level : ℝ)
    (before : ∀ k, level ≤ d start k) (after : ∃ k, d finish k ≤ level) :
    ∃ t, (∀ k, level ≤ d t k) ∧ ∃ k, d t k = level := by
  let minimum (t : T) := sInf (d t '' Set.univ)
  have hc : Continuous minimum := isCompact_univ.continuous_sInf cont
  have attained (t : T) : ∃ k, minimum t = d t k ∧ ∀ k', d t k ≤ d t k' := by
    have sliceCont : Continuous (d t) := cont.comp (Continuous.prodMk_right t)
    obtain ⟨k,_,eq,least⟩ := isCompact_univ.exists_sInf_image_eq_and_le
      Set.univ_nonempty sliceCont.continuousOn
    exact ⟨k,eq,fun k' => least k' trivial⟩
  obtain ⟨a,ea,_⟩ := attained start
  obtain ⟨b,eb,lb⟩ := attained finish
  obtain ⟨w,hw⟩ := after
  have lower : minimum finish ≤ level := eb ▸ (lb w).trans hw
  have upper : level ≤ minimum start := ea ▸ before a
  obtain ⟨t,et⟩ := intermediate_value_univ finish start hc ⟨lower,upper⟩
  obtain ⟨k,ek,lk⟩ := attained t
  exact ⟨t,fun k' => (et.symm.trans ek).le.trans (lk k'),k,ek.symm.trans et⟩

private theorem symmetry_image {A : Finset Cell} (sym : CentrallySymmetric A)
    (f : Cell → Cell) (mapCenter : Cell → Cell)
    (h : ∀ k p : Cell, f (k.1-p.1,k.2-p.2) =
      ((mapCenter k).1-(f p).1,(mapCenter k).2-(f p).2)) : CentrallySymmetric (A.image f) := by
  obtain ⟨k,hk⟩ := sym
  refine ⟨mapCenter k,?_⟩
  calc
    _ = (A.image (fun p => (k.1-p.1,k.2-p.2))).image f := by
      rw [Finset.image_image,Finset.image_image]
      apply congrArg (fun g : Cell → Cell => A.image g)
      funext p
      exact (h k p).symm
    _ = _ := by rw [hk]

theorem symmetric_first_iff_second (u : Split S) : CentrallySymmetric u.first ↔ CentrallySymmetric u.second := by
  constructor
  · intro h
    rw [← u.rotated]
    exact symmetry_image h (quarter u.shift) (fun k => (2*u.shift.1-k.2,2*u.shift.2+k.1))
      (fun _ _ => by apply Prod.ext <;> dsimp [quarter] <;> omega)
  · intro h
    have pred : u.second.image (unquarter u.shift) = u.first := by
      rw [← u.rotated,Finset.image_image]
      simp [Function.comp_def]
    rw [← pred]
    exact symmetry_image h (unquarter u.shift) (fun k => (k.2-2*u.shift.2,2*u.shift.1-k.1))
      (fun _ _ => by apply Prod.ext <;> dsimp [unquarter] <;> omega)

theorem uniqueness_of_symmetric_piece (u v : Split S)
    (h : CentrallySymmetric u.first ∨ CentrallySymmetric u.second) : SamePartition u v :=
  uniqueness_of_centrally_symmetric_first u v (h.elim id (symmetric_first_iff_second u).mpr)

/-! ## Connected components used at the outside of the board -/

structure ComponentOf (E L : Finset Cell) : Prop where
  subset : L ⊆ E
  connected : Connected L
  closed : ∀ a ∈ L, ∀ b ∈ E, Adjacent a b → b ∈ L

private theorem component_end {E L : Finset Cell} (h : ComponentOf E L) {a b : Cell}
    (w : Walk E a b) (ha : a ∈ L) : b ∈ L := by
  induction w with
  | nil => exact ha
  | snoc _ e hb ih => exact h.closed _ ih _ hb e

private theorem component_subset {E L K : Finset Cell} (h : ComponentOf E L) (hk : Connected K)
    (sub : K ⊆ E) {p : Cell} (hp : p ∈ L) (pk : p ∈ K) : K ⊆ L := by
  intro q hq
  obtain ⟨w⟩ := hk p pk q hq
  exact component_end h (w.weaken sub) hp

private theorem connected_image {E : Finset Cell} (h : Connected E) (f : Cell → Cell)
    (edges : ∀ a b, Adjacent a b → Adjacent (f a) (f b)) : Connected (E.image f) := by
  intro x hx y hy
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hy
  exact (h p hp q hq).map fun w => w.mapCells f edges

private theorem connected_union {A B : Finset Cell} (ca : Connected A) (cb : Connected B)
    {k : Cell} (ha : k ∈ A) (hb : k ∈ B) : Connected (A ∪ B) := by
  intro p hp q hq
  have p₁ : Nonempty (Walk (A ∪ B) p k) := by
    rcases Finset.mem_union.mp hp with hm|hm
    · exact (ca p hm k ha).map (·.weaken Finset.subset_union_left)
    · exact (cb p hm k hb).map (·.weaken Finset.subset_union_right)
  have p₂ : Nonempty (Walk (A ∪ B) k q) := by
    rcases Finset.mem_union.mp hq with hm|hm
    · exact (ca k ha q hm).map (·.weaken Finset.subset_union_left)
    · exact (cb k hb q hm).map (·.weaken Finset.subset_union_right)
  obtain ⟨w⟩ := p₁
  exact p₂.map w.append

private theorem exit_edge {E K : Finset Cell} {p q : Cell} (w : Walk E p q)
    (hp : p ∈ K) (hq : q ∉ K) : ∃ a ∈ E, ∃ b ∈ E, a ∈ K ∧ b ∉ K ∧ Adjacent a b := by
  induction w with
  | nil => exact (hq hp).elim
  | @snoc a b w e hb ih =>
    by_cases ha : a ∈ K
    · exact ⟨a,w.end_mem,b,hb,ha,hq,e⟩
    · exact ih ha

private theorem paired_adj (r s a b : Cell) (e : Adjacent a b) : Adjacent (paired r s a) (paired r s b) :=
  quarter_adj s _ _ (quarter_adj r _ _ e)

private def symmetrize (u v : Split S) (L : Finset Cell) := L ∪ L.image (paired u.shift v.shift)

private theorem symmetrize_image (u v : Split S) (L : Finset Cell) :
    (symmetrize u v L).image (paired u.shift v.shift) = symmetrize u v L := by
  simp only [symmetrize,Finset.image_union,Finset.image_image,Function.comp_def,paired_twice,Finset.image_id']
  exact Finset.union_comm ..

private theorem symmetrize_connected (u v : Split S) {L : Finset Cell} (h : Connected L)
    {p : Cell} (hp : p ∈ L) (hh : paired u.shift v.shift p ∈ L) : Connected (symmetrize u v L) :=
  connected_union h (connected_image h _ (paired_adj u.shift v.shift)) hh (Finset.mem_image_of_mem _ hp)

private theorem symmetrize_free (u v : Split S) {L : Finset Cell} (sub : L ⊆ u.first ∩ v.second) :
    Disjoint (symmetrize u v L) ((symmetrize u v L).image (quarter u.shift)) := by
  have onBoard {p : Cell} (hp : p ∈ symmetrize u v L) (hm : p ∈ S) : p ∈ u.first ∧ p ∈ v.second := by
    rcases Finset.mem_union.mp hp with h|h
    · exact Finset.mem_inter.mp (sub h)
    · obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨ha,hd⟩ := Finset.mem_inter.mp (sub hz)
      have hc := v.first_iff.mpr ⟨u.of_second (u.quarter_mem ha),hm⟩
      have k := (core_second u v z).mpr ⟨hd,v.quarter_mem hc⟩
      exact ((mem_core u v z).mp k).2
  apply Finset.disjoint_left.mpr
  intro p hp him
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp him
  rcases Finset.mem_union.mp hz with h|h
  · have hb := u.quarter_mem (Finset.mem_inter.mp (sub h)).1
    exact Finset.disjoint_left.mp u.apart (onBoard hp (u.of_second hb)).1 hb
  · obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
    rw [quarter_paired] at hp
    have hc := v.pred_mem (Finset.mem_inter.mp (sub hy)).2
    exact Finset.disjoint_left.mp v.apart hc (onBoard hp (v.of_first hc)).2

/-- Cells on a support line or side-adjacent to the unbounded empty component. -/
def Exposed (u v : Split S) (m M : ℤ) (p : Cell) : Prop :=
  axisX u.shift v.shift p = m ∨ axisX u.shift v.shift p = M ∨
  axisY u.shift v.shift p = m ∨ axisY u.shift v.shift p = M ∨
  ∃ q, Adjacent p q ∧ ExteriorCell S q

/-- The part of the outside-component assertion needed to build the protected
region. Each mixed colour must have a component containing all of its cells
on a support line or next to the unbounded empty component. -/
def OutsideComponent (u v : Split S) (m M : ℤ) (L : Finset Cell) : Prop :=
  ComponentOf (u.first ∩ v.second) L ∧
  ∀ p ∈ u.first ∩ v.second, Exposed u v m M p → p ∈ L

/-- A finite connected, half-turn invariant region, disjoint from its quarter
turn, containing all the indicated core cells and their half-turn partners. -/
structure ProtectedRegion (u v : Split S) (L U : Finset Cell) : Prop where
  nonempty : U.Nonempty
  connected : Connected U
  invariant : U.image (paired u.shift v.shift) = U
  free : Disjoint U (U.image (quarter u.shift))
  contains : core u v ∩ L ⊆ U

theorem protected_of_outside_components (u v : Split S) (hn : ¬SamePartition u v) (hr : u.shift ≠ v.shift)
    {m M : ℤ} (h : Support u v m M) {L F : Finset Cell} (outL : OutsideComponent u v m M L)
    (outF : OutsideComponent v u (mirrorOffset u v-M) (mirrorOffset u v-m) F) :
    ∃ U, ProtectedRegion u v L U := by
  obtain ⟨r,rS,rx⟩ := h.right
  obtain ⟨b,bS,by'⟩ := h.bottom
  have rk := (support_sides u v hr h rS).1 (.inl rx)
  have bk := (support_sides u v hr h bS).1 (.inr by')
  have rL := outL.2 r (Finset.mem_inter.mpr ((mem_core u v r).mp rk).1) (.inr (.inl rx))
  have bL := outL.2 b (Finset.mem_inter.mpr ((mem_core u v b).mp bk).1) (.inr (.inr (.inl by')))
  by_cases sub : L ⊆ core u v
  · let R := quarter u.shift
    let H := paired u.shift v.shift
    let J := paired v.shift u.shift
    have rrF : R r ∈ F := by
      have mixed := quarter_core u v rk
      apply outF.2 (R r) (by simpa [Finset.inter_comm] using mixed)
      right; right; left
      rw [axisY_swap u.shift v.shift]
      simp [R,rx,mirrorOffset]
    have bhF : R (H b) ∈ F := by
      have mixed := quarter_core u v ((paired_mem_core u v b).mpr bk)
      apply outF.2 _ (by simpa [R,H,Finset.inter_comm] using mixed)
      right; left
      rw [axisX_swap u.shift v.shift]
      simp [R,H,quarter_paired,inv_x₁,by',mirrorOffset]
    have RL : L.image R ⊆ F := by
      apply component_subset outF.1 (connected_image outL.1.connected _ (quarter_adj _)) _ rrF (Finset.mem_image_of_mem R rL)
      intro x hx
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
      simpa [R,Finset.inter_comm] using quarter_core u v (sub hp)
    have RHL : (L.image H).image R ⊆ F := by
      apply component_subset outF.1 (connected_image (connected_image outL.1.connected _ (paired_adj _ _)) _ (quarter_adj _)) _ bhF
        (Finset.mem_image_of_mem R (Finset.mem_image_of_mem H bL))
      intro x hx
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
      simpa [H,R,Finset.inter_comm] using quarter_core u v ((paired_mem_core u v q).mpr (sub hq))
    let W := symmetrize v u F
    let U := W.image (unquarter u.shift)
    have rev : W.image (quarter v.shift) = U := by
      calc
        _ = W.image ((unquarter u.shift) ∘ J) := by
          apply congrArg (fun f : Cell → Cell => W.image f)
          funext p; simp [J,paired]
        _ = (W.image J).image (unquarter u.shift) := (Finset.image_image ..).symm
        _ = U := by rw [show W.image J=W from symmetrize_image v u F]
    have ru : U.image R = W := by simp [U,R,Finset.image_image,Function.comp_def]
    have jr : J (R r) ∈ F := RHL (Finset.mem_image_of_mem R (Finset.mem_image_of_mem H rL))
    have connW := symmetrize_connected v u outF.1.connected rrF jr
    have included {p : Cell} (hp : p ∈ L) : p ∈ U := by
      have hR : R p ∈ W := Finset.mem_union_left _ (RL (Finset.mem_image_of_mem R hp))
      exact Finset.mem_image.mpr ⟨R p,hR,unquarter_quarter ..⟩
    refine ⟨U,⟨⟨r,included rL⟩,?_,?_,?_,fun _ hp => included (Finset.mem_inter.mp hp).2⟩⟩
    · rw [← rev]
      exact connected_image connW _ (quarter_adj _)
    · change (W.image (unquarter u.shift)).image H = U
      rw [Finset.image_image]
      convert rev using 2
      funext p; exact paired_unquarter ..
    · change Disjoint U (U.image R)
      rw [ru,← rev]
      exact (symmetrize_free v u outF.1.subset).symm
  · obtain ⟨z,hz,hzk⟩ := Finset.not_subset.mp sub
    obtain ⟨w⟩ := outL.1.connected r rL z hz
    obtain ⟨a,ha,t,ht,ak,tk,edge⟩ := exit_edge w rk hzk
    have mk := (paired_mem_core u v a).mpr ak
    have ext := remainder_partner_exterior u v hn (Finset.mem_sdiff.mpr ⟨outL.1.subset ht,tk⟩)
    have hl := outL.2 _ (Finset.mem_inter.mpr ((mem_core u v _).mp mk).1)
      (.inr (.inr (.inr (.inr ⟨_,paired_adj _ _ _ _ edge,ext⟩))))
    refine ⟨symmetrize u v L,⟨⟨r,Finset.mem_union_left _ rL⟩,
      symmetrize_connected u v outL.1.connected ha hl,symmetrize_image u v L,
      symmetrize_free u v outL.1.subset, fun _ hp => Finset.mem_union_left _ (Finset.mem_inter.mp hp).2⟩⟩

/-! ## Crossing counts on the dual square grid

A dual vertex (i,j) represents the face with lower left corner (i,j).
Its geometric position is (i+1/2,j+1/2). For a closed dual walk the winding
at neighbouring primal cells differs by the signed number of traversals of
the dual edge between them. This includes walks with repeated edges.
-/

def dualRay (a b p : Cell) : ℤ :=
  if a.2 < p.2 ∧ p.2 ≤ b.2 ∧ p.1 ≤ a.1 then 1
  else if b.2 < p.2 ∧ p.2 ≤ a.2 ∧ p.1 ≤ a.1 then -1 else 0

private def rayEnd (a p : Cell) : ℤ := if p.1 ≤ a.1 ∧ a.2=p.2 then 1 else 0

def orientedEdge (a b c d : Cell) : ℤ :=
  if a=c ∧ b=d then 1 else if a=d ∧ b=c then -1 else 0

private theorem ray_east (a b p : Cell) (e : Adjacent a b) :
    dualRay a b p - dualRay a b (p.1+1,p.2) = orientedEdge a b (p.1,p.2-1) p := by
  rcases a with ⟨x,y⟩
  rcases p with ⟨u,v⟩
  rcases e with rfl|rfl|rfl|rfl <;>
    simp (disch := omega) [dualRay,orientedEdge] <;> split_ifs <;> omega

private theorem ray_north (a b p : Cell) (e : Adjacent a b) :
    dualRay a b p - dualRay a b (p.1,p.2+1) =
      -orientedEdge a b (p.1-1,p.2) p + rayEnd b p - rayEnd a p := by
  rcases a with ⟨x,y⟩
  rcases p with ⟨u,v⟩
  rcases e with rfl|rfl|rfl|rfl <;>
    simp (disch := omega) [dualRay,orientedEdge,rayEnd] <;> split_ifs <;> omega

def Walk.edgeSum {E : Finset Cell} {a b : Cell} (w : Walk E a b) (f : Cell → Cell → ℤ) : ℤ :=
  match w with
  | .nil _ => 0
  | .snoc (q := p) (r := q) v _ _ => v.edgeSum f + f p q

def Walk.winding {E : Finset Cell} {a b : Cell} (w : Walk E a b) (p : Cell) : ℤ :=
  w.edgeSum (fun c d => dualRay c d p)

def Walk.traversals {E : Finset Cell} {a b : Cell} (w : Walk E a b) (p q : Cell) : ℤ :=
  w.edgeSum (fun c d => orientedEdge c d p q)

theorem Walk.winding_east {E : Finset Cell} {a b : Cell} (w : Walk E a b) (p : Cell) :
    w.winding p - w.winding (p.1+1,p.2) = w.traversals (p.1,p.2-1) p := by
  induction w with
  | nil => simp [winding,traversals,edgeSum]
  | @snoc q r w e _ ih =>
    have h := ray_east q r p e
    simp only [winding,traversals,edgeSum] at ih ⊢
    omega

private theorem winding_north_open {E : Finset Cell} {a b : Cell} (w : Walk E a b) (p : Cell) :
    w.winding p - w.winding (p.1,p.2+1) =
      -w.traversals (p.1-1,p.2) p + rayEnd b p - rayEnd a p := by
  induction w with
  | nil => simp [Walk.winding,Walk.traversals,Walk.edgeSum]
  | @snoc q r w e _ ih =>
    have h := ray_north q r p e
    simp only [Walk.winding,Walk.traversals,Walk.edgeSum] at ih ⊢
    omega

theorem Walk.winding_north {E : Finset Cell} {a : Cell} (w : Walk E a a) (p : Cell) :
    w.winding p - w.winding (p.1,p.2+1) = -w.traversals (p.1-1,p.2) p := by
  have := winding_north_open w p
  omega

/-- The dual walk has zero net traversal across every internal edge of A. -/
def AvoidsInternalEdges {E : Finset Cell} {a : Cell} (w : Walk E a a) (A : Finset Cell) : Prop :=
  (∀ p ∈ A, (p.1+1,p.2) ∈ A → w.traversals (p.1,p.2-1) p = 0) ∧
  (∀ p ∈ A, (p.1,p.2+1) ∈ A → w.traversals (p.1-1,p.2) p = 0)

private theorem winding_eq_along {E A : Finset Cell} {c a b : Cell} (w : Walk E c c)
    (avoid : AvoidsInternalEdges w A) (path : Walk A a b) : w.winding a = w.winding b := by
  have east (p : Cell) (hp : p ∈ A) (hq : (p.1+1,p.2) ∈ A) :
      w.winding p = w.winding (p.1+1,p.2) := by
    have := w.winding_east p
    have := avoid.1 p hp hq
    omega
  have north (p : Cell) (hp : p ∈ A) (hq : (p.1,p.2+1) ∈ A) :
      w.winding p = w.winding (p.1,p.2+1) := by
    have := w.winding_north p
    have := avoid.2 p hp hq
    omega
  induction path with
  | nil => rfl
  | @snoc q r v e hr ih =>
    apply ih.trans
    rcases q with ⟨x,y⟩
    rcases e with rfl|rfl|rfl|rfl
    · exact east _ v.end_mem hr
    · simpa using (east (x-1,y) hr (by simpa using v.end_mem)).symm
    · exact north _ v.end_mem hr
    · simpa using (north (x,y-1) hr (by simpa using v.end_mem)).symm

/-- Every dual cycle avoiding the internal edges of two connected pieces
gives one constant winding difference between them. In particular it cannot
cross just a nonempty proper subset of their interface once. -/
theorem common_interface_winding {E : Finset Cell} {o : Cell} (w : Walk E o o) (u : Split S)
    (hA : AvoidsInternalEdges w u.first) (hB : AvoidsInternalEdges w u.second) :
    ∃ k : ℤ, ∀ p ∈ u.first, ∀ q ∈ u.second, w.winding p - w.winding q = k := by
  obtain ⟨a,ha⟩ := u.inhabited_first
  obtain ⟨b,hb⟩ := u.inhabited_second
  refine ⟨w.winding a-w.winding b,?_⟩
  intro p hp q hq
  obtain ⟨ac⟩ := u.connected_first p hp a ha
  obtain ⟨bc⟩ := u.connected_second q hq b hb
  rw [winding_eq_along w hA ac,winding_eq_along w hB bc]

/-! ## Reading the two colourings along the outside boundary -/

theorem adjacent_reverse {a b : Cell} (h : Adjacent a b) : Adjacent b a := by
  rcases a with ⟨x,y⟩
  rcases h with rfl|rfl|rfl|rfl <;> simp [Adjacent]

def Walk.reverse {E : Finset Cell} {a b : Cell} (w : Walk E a b) : Walk E b a :=
  match w with
  | .nil h => .nil h
  | .snoc v e h => ((Walk.nil h).snoc (adjacent_reverse e) v.end_mem).append v.reverse

noncomputable def componentAt (E : Finset Cell) (a : Cell) : Finset Cell := by
  classical
  exact E.filter fun p => Nonempty (Walk E a p)

private theorem mem_componentAt {E : Finset Cell} {a p : Cell} :
    p ∈ componentAt E a ↔ p ∈ E ∧ Nonempty (Walk E a p) := by
  classical
  exact Finset.mem_filter

private theorem walk_in_component {E : Finset Cell} {a b : Cell} (w : Walk E a b) :
    Nonempty (Walk (componentAt E a) a b) := by
  induction w with
  | nil h => exact ⟨.nil (mem_componentAt.mpr ⟨h,⟨.nil h⟩⟩)⟩
  | snoc v e h ih =>
    exact ih.map fun s => s.snoc e (mem_componentAt.mpr ⟨h,⟨v.snoc e h⟩⟩)

theorem componentAt_isComponent (E : Finset Cell) (a : Cell) : ComponentOf E (componentAt E a) := by
  refine ⟨fun _ h => (mem_componentAt.mp h).1,?_,?_⟩
  · intro p hp q hq
    obtain ⟨ap⟩ := (mem_componentAt.mp hp).2
    obtain ⟨aq⟩ := (mem_componentAt.mp hq).2
    obtain ⟨pa⟩ := walk_in_component ap
    exact (walk_in_component aq).map fun w => pa.reverse.append w
  · intro p hp q hq e
    exact mem_componentAt.mpr ⟨hq,(mem_componentAt.mp hp).2.map (fun w => w.snoc e hq)⟩

/-- A boundary tour may revisit vertices and can go out and back along a bridge. -/
structure BoundaryTour (S : Finset Cell) where
  length : ℕ
  vertex : ℕ → Cell
  closed : vertex length = vertex 0
  onBoard : ∀ i ≤ length, vertex i ∈ S
  step : ∀ i < length, vertex i = vertex (i+1) ∨ Adjacent (vertex i) (vertex (i+1))

/-- Number of changes of a two-colouring on the first n steps. -/
def changes (colour : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 => changes colour n + if colour n = colour (n+1) then 0 else 1

private theorem changes_mono (c : ℕ → Bool) : Monotone (changes c) :=
  monotone_nat_of_le_succ fun n => by simp only [changes]; omega

private theorem changes_strict {c : ℕ → Bool} {i j : ℕ} (h : i ≤ j) (unequal : c i ≠ c j) :
    changes c i < changes c j := by
  induction j, h using Nat.le_induction with
  | base => exact (unequal rfl).elim
  | succ n h ih =>
    by_cases e : c n = c (n+1)
    · simpa [changes,e] using ih (fun f => unequal (f.trans e))
    · have := changes_mono c h
      simp [changes,e]
      omega

private theorem in_interval_of_two_changes {c : ℕ → Bool} {n i j k : ℕ}
    (h₀ : c 0 = false) (hn : c n = false) (cut : changes c n ≤ 2)
    (ij : i ≤ j) (jk : j ≤ k) (kn : k ≤ n) (hi : c i = true) (hk : c k = true) : c j = true := by
  cases hj : c j with
  | true => rfl
  | false =>
    have a := changes_strict (c := c) (Nat.zero_le i) (by simp [h₀,hi])
    have b := changes_strict (c := c) ij (by simp [hi,hj])
    have d := changes_strict (c := c) jk (by simp [hj,hk])
    have e := changes_strict (c := c) kn (by simp [hk,hn])
    omega

def BoundaryTour.colour (t : BoundaryTour S) (A : Finset Cell) (i : ℕ) : Bool := decide (t.vertex i ∈ A)

private theorem tour_segment (t : BoundaryTour S) (E : Finset Cell) {i j : ℕ}
    (ij : i ≤ j) (jn : j ≤ t.length) (inside : ∀ k, i ≤ k → k ≤ j → t.vertex k ∈ E) :
    Nonempty (Walk E (t.vertex i) (t.vertex j)) := by
  induction j, ij using Nat.le_induction with
  | base => exact ⟨.nil (inside i le_rfl le_rfl)⟩
  | succ n h ih =>
    obtain ⟨w⟩ := ih (by omega) (fun k hk hl => inside k hk (by omega))
    rcases t.step n (by omega) with eq|e
    · exact eq ▸ ⟨w⟩
    · exact ⟨w.snoc e (inside _ (by omega) le_rfl)⟩

/-- If the outside tour starts in the opposite mixed colour and each cut
changes colour at most twice, all exposed cells of the given mixed colour
are in one side-connected component. Repeated visits cause no exception. -/
theorem outsideComponent_of_tour (u v : Split S) (hr : u.shift ≠ v.shift)
    {m M : ℤ} (support : Support u v m M) (t : BoundaryTour S)
    (base : t.vertex 0 ∈ u.second ∩ v.first)
    (visits : ∀ p ∈ u.first ∩ v.second, Exposed u v m M p →
      ∃ i ≤ t.length, t.vertex i = p)
    (cutA : changes (t.colour u.first) t.length ≤ 2)
    (cutD : changes (t.colour v.second) t.length ≤ 2) :
    ∃ L, OutsideComponent u v m M L := by
  let Y := u.first ∩ v.second
  have segment {i j : ℕ} (ij : i ≤ j) (jn : j ≤ t.length)
      (hi : t.vertex i ∈ Y) (hj : t.vertex j ∈ Y) : Nonempty (Walk Y (t.vertex i) (t.vertex j)) := by
    apply tour_segment t Y ij jn
    intro k ik kj
    have col (A : Finset Cell) (atZero : t.vertex 0 ∉ A)
        (bound : changes (t.colour A) t.length ≤ 2)
        (ai : t.vertex i ∈ A) (aj : t.vertex j ∈ A) : t.vertex k ∈ A := by
      have one := in_interval_of_two_changes (c := t.colour A)
        (by simp [BoundaryTour.colour,atZero]) (by simp [BoundaryTour.colour,t.closed,atZero])
        bound ik kj jn (by simpa [BoundaryTour.colour] using ai) (by simpa [BoundaryTour.colour] using aj)
      simpa [BoundaryTour.colour] using one
    exact Finset.mem_inter.mpr ⟨col _ (fun h => Finset.disjoint_left.mp u.apart h (Finset.mem_inter.mp base).1)
        cutA (Finset.mem_inter.mp hi).1 (Finset.mem_inter.mp hj).1,
      col _ (fun h => Finset.disjoint_left.mp v.apart (Finset.mem_inter.mp base).2 h)
        cutD (Finset.mem_inter.mp hi).2 (Finset.mem_inter.mp hj).2⟩
  obtain ⟨a,ha,ax⟩ := support.right
  have ak := (support_sides u v hr support ha).1 (.inl ax)
  have ay : a ∈ Y := Finset.mem_inter.mpr ((mem_core u v a).mp ak).1
  obtain ⟨i,il,ei⟩ := visits a ay (.inr (.inl ax))
  refine ⟨componentAt Y a,componentAt_isComponent Y a,?_⟩
  intro p hp exposed
  obtain ⟨j,jl,ej⟩ := visits p hp exposed
  apply mem_componentAt.mpr
  refine ⟨hp,?_⟩
  rcases le_total i j with ij|ji
  · simpa only [ei,ej] using segment ij jl (ei.symm ▸ ay) (ej.symm ▸ hp)
  · simpa only [ei,ej] using (segment ji il (ej.symm ▸ hp) (ei.symm ▸ ay)).map Walk.reverse

/-! ## Exterior empty cells and oriented boundary circuits -/

private theorem empty_reverse {p q : Cell} (h : EmptyReach S p q) : EmptyReach S q p := by
  obtain ⟨U,hd,⟨w⟩⟩ := h
  exact ⟨U,hd,⟨w.reverse⟩⟩

private theorem empty_line (v : ℤ → Cell) (free : ∀ i, v i ∉ S)
    (steps : ∀ i, Adjacent (v i) (v (i+1))) (i j : ℤ) : EmptyReach S (v i) (v j) := by
  refine Int.inductionOn' (motive := fun k => EmptyReach S (v i) (v k)) j i (empty_refl (free i)) ?_ ?_
  · exact fun k _ ih => empty_snoc ih (steps k) (free _)
  · intro k _ ih
    exact empty_snoc ih (by simpa using adjacent_reverse (steps (k-1))) (free _)

/-- All exterior empty cells lie in the same edge-connected component. The
finite board fits inside a box, whose exterior rows and columns connect. -/
theorem exterior_connected {p q : Cell} (hp : ExteriorCell S p) (hq : ExteriorCell S q) :
    EmptyReach S p q := by
  let size (a : Cell) : ℤ := max |a.1| |a.2|
  let T := insert 0 (S.image size)
  let N := T.max' ⟨0,Finset.mem_insert_self ..⟩
  let I := Finset.Icc (-N) N
  have coords {a : Cell} (ha : a∈S) : a.1∈I ∧ a.2∈I := by
    have h := T.le_max' (size a) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem size ha))
    exact ⟨Finset.mem_Icc.mpr (abs_le.mp ((le_max_left ..).trans h)),
      Finset.mem_Icc.mpr (abs_le.mp ((le_max_right ..).trans h))⟩
  have off : N+1∉I := by simp [I]
  have row (y : ℤ) (hy : y∉I) (a b : ℤ) : EmptyReach S (a,y) (b,y) :=
    empty_line (fun i => (i,y)) (fun _ h => hy (coords h).2) (fun _ => .inl rfl) a b
  have col (x : ℤ) (hx : x∉I) (a b : ℤ) : EmptyReach S (x,a) (x,b) :=
    empty_line (fun i => (x,i)) (fun _ h => hx (coords h).1) (fun _ => .inr (.inr (.inl rfl))) a b
  have escape (a : Cell) (h : a∉I ×ˢ I) : EmptyReach S a (N+1,N+1) := by
    by_cases hx : a.1∈I
    · have hy : a.2∉I := fun m => h (Finset.mem_product.mpr ⟨hx,m⟩)
      exact empty_trans (row _ hy _ (N+1)) (col _ off _ _)
    · exact empty_trans (col _ hx _ (N+1)) (row _ off _ _)
  obtain ⟨a,ha,wa⟩ := hp (I ×ˢ I)
  obtain ⟨b,hb,wb⟩ := hq (I ×ˢ I)
  exact empty_trans (empty_trans wa (escape a ha)) (empty_reverse (empty_trans wb (escape b hb)))


inductive Direction | east | north | west | south deriving DecidableEq

instance : Fintype Direction :=
  ⟨{.east,.north,.west,.south}, by intro d; cases d <;> decide⟩

namespace Direction
def left : Direction → Direction
  | .east => .north | .north => .west | .west => .south | .south => .east
def right : Direction → Direction
  | .east => .south | .north => .east | .west => .north | .south => .west
def opposite : Direction → Direction
  | .east => .west | .north => .south | .west => .east | .south => .north
def step (d : Direction) (p : Cell) : Cell :=
  match d with
  | .east => (p.1+1,p.2) | .north => (p.1,p.2+1)
  | .west => (p.1-1,p.2) | .south => (p.1,p.2-1)
def corner (d : Direction) (p : Cell) : Cell :=
  match d with
  | .east => (p.1,p.2-1) | .north => p
  | .west => (p.1-1,p.2) | .south => (p.1-1,p.2-1)
end Direction

abbrev CellSide := Cell × Direction

def isBoundarySide (A : Finset Cell) (s : CellSide) : Prop := s.1 ∈ A ∧ s.2.step s.1 ∉ A

/-- Follow the boundary with the occupied cells on the left. The choice at a
diagonal contact continues around the current cell. Reversing the turn follows
the same boundary backwards. -/
def moveSide (A : Finset Cell) (turn : Direction → Direction) (s : CellSide) : CellSide :=
  let t := turn s.2
  let p := t.step s.1
  if p ∉ A then (s.1,t) else if s.2.step p ∉ A then (p,s.2) else (s.2.step p,t.opposite)

theorem moveSide_valid (A : Finset Cell) {s : CellSide} (hs : isBoundarySide A s)
    (turn : Direction → Direction) (ht : turn=Direction.left ∨ turn=Direction.right) :
    isBoundarySide A (moveSide A turn s) := by
  rcases s with ⟨⟨x,y⟩,d⟩
  rcases hs with ⟨hp,hq⟩
  by_cases h₁ : (turn d).step (x,y) ∈ A <;>
    by_cases h₂ : d.step ((turn d).step (x,y)) ∈ A <;>
    rcases ht with rfl|rfl <;> cases d <;>
      simp_all [moveSide,isBoundarySide,Direction.step,Direction.left,Direction.right,Direction.opposite]

private theorem moveSide_back (A : Finset Cell) {s : CellSide} (hs : isBoundarySide A s) :
    moveSide A Direction.right (moveSide A Direction.left s) = s := by
  rcases s with ⟨⟨x,y⟩,d⟩
  rcases hs with ⟨hp,hq⟩
  by_cases h₁ : d.left.step (x,y) ∈ A <;>
    by_cases h₂ : d.step (d.left.step (x,y)) ∈ A <;> cases d <;>
      simp_all [moveSide,Direction.left,Direction.right,Direction.step,Direction.opposite]

private theorem moveSide_corner (A : Finset Cell) (s : CellSide) :
    (moveSide A Direction.left s).2.corner (moveSide A Direction.left s).1 =
    s.2.left.corner s.1 := by
  rcases s with ⟨⟨x,y⟩,d⟩
  by_cases h₁ : d.left.step (x,y) ∈ A <;>
    by_cases h₂ : d.step (d.left.step (x,y)) ∈ A <;> cases d <;>
      simp_all [moveSide,Direction.left,Direction.step,Direction.opposite,Direction.corner]

def boundarySides (A : Finset Cell) : Finset CellSide :=
  (A ×ˢ (Finset.univ : Finset Direction)).filter fun s => s.2.step s.1 ∉ A

theorem mem_boundarySides {A : Finset Cell} {s : CellSide} :
    s ∈ boundarySides A ↔ isBoundarySide A s := by
  simp [boundarySides,isBoundarySide]

def nextBoundarySide (A : Finset Cell) (s : boundarySides A) : boundarySides A :=
  ⟨moveSide A Direction.left s.val,
    mem_boundarySides.mpr (moveSide_valid A (mem_boundarySides.mp s.property) _ (.inl rfl))⟩

private theorem nextBoundarySide_injective (A : Finset Cell) : Function.Injective (nextBoundarySide A) := by
  intro s t eq
  apply Subtype.ext
  have h := congrArg (fun x : boundarySides A => moveSide A Direction.right x.val) eq
  exact (moveSide_back A (mem_boundarySides.mp s.property)).symm.trans
    (h.trans (moveSide_back A (mem_boundarySides.mp t.property)))

/-- Following oriented sides starting at any given boundary side runs around
a finite closed contour, even if different parts of the board touch at a corner. -/
theorem boundary_side_returns (A : Finset Cell) (s : boundarySides A) :
    ∃ n > 0, (nextBoundarySide A)^[n] s = s :=
  (nextBoundarySide_injective A).mem_periodicPts s

def dualCorner (s : CellSide) : Cell := s.2.corner s.1

theorem contour_end (A : Finset Cell) (s : boundarySides A) :
    dualCorner (nextBoundarySide A s).val = s.val.2.left.corner s.val.1 :=
  moveSide_corner A s.val

theorem contour_step (A : Finset Cell) (s : boundarySides A) :
    Adjacent (dualCorner s.val) (dualCorner (nextBoundarySide A s).val) := by
  rw [contour_end]
  obtain ⟨⟨⟨x,y⟩,d⟩,_⟩ := s
  cases d <;> simp [dualCorner,Direction.corner,Direction.left,Adjacent]

def dualEnd (s : CellSide) : Cell := s.2.left.corner s.1

private theorem side_adj (s : CellSide) : Adjacent (dualCorner s) (dualEnd s) := by
  rcases s with ⟨⟨x,y⟩,d⟩
  cases d <;> simp [dualCorner,dualEnd,Direction.corner,Direction.left,Adjacent]

def oppositeSide (s : CellSide) : CellSide := (s.2.step s.1,s.2.opposite)

private theorem opposite_begin (s : CellSide) : dualCorner (oppositeSide s) = dualEnd s := by
  rcases s with ⟨⟨x,y⟩,d⟩
  cases d <;> simp [oppositeSide,dualCorner,dualEnd,Direction.left,Direction.opposite,Direction.step,Direction.corner]

private theorem opposite_end (s : CellSide) : dualEnd (oppositeSide s) = dualCorner s := by
  rcases s with ⟨⟨x,y⟩,d⟩
  cases d <;> simp [oppositeSide,dualCorner,dualEnd,Direction.left,Direction.opposite,Direction.step,Direction.corner]

private theorem side_coordinates_inj {s t : CellSide}
    (a : dualCorner s = dualCorner t) (b : dualEnd s = dualEnd t) : s=t := by
  rcases s with ⟨⟨x,y⟩,d⟩
  rcases t with ⟨⟨u,v⟩,e⟩
  cases d <;> cases e <;> simp [dualCorner,dualEnd,Direction.left,Direction.corner] at a b ⊢ <;> omega

private theorem side_ne_opposite (s : CellSide) : s ≠ oppositeSide s := by
  rcases s with ⟨p,d⟩
  cases d <;> simp [oppositeSide,Direction.opposite]

private theorem side_cross (s t : CellSide) :
    orientedEdge (dualCorner s) (dualEnd s) (dualCorner t) (dualEnd t) =
      (if s=t then 1 else 0) - (if s=oppositeSide t then 1 else 0) := by
  have straight : (dualCorner s=dualCorner t ∧ dualEnd s=dualEnd t) ↔ s=t :=
    ⟨fun ⟨a,b⟩ => side_coordinates_inj a b, fun h => h ▸ ⟨rfl,rfl⟩⟩
  have back : (dualCorner s=dualEnd t ∧ dualEnd s=dualCorner t) ↔ s=oppositeSide t := by
    rw [← opposite_begin t,← opposite_end t]
    exact ⟨fun ⟨a,b⟩ => side_coordinates_inj a b, fun h => h ▸ ⟨rfl,rfl⟩⟩
  unfold orientedEdge
  simp only [straight,back]
  by_cases e : s=t
  · subst s; simp [side_ne_opposite]
  · by_cases h : s=oppositeSide t <;> simp [e,h,Ne.symm (side_ne_opposite t)]

private theorem cross_sum (C : Finset CellSide) (t : CellSide) :
    (∑ s ∈ C, orientedEdge (dualCorner s) (dualEnd s) (dualCorner t) (dualEnd t)) =
    (if t∈C then 1 else 0) - (if oppositeSide t∈C then 1 else 0) := by
  simp [side_cross,Finset.sum_sub_distrib]

/-- A selection of whole boundary circuits of the cell set. -/
def ClosedSides (A : Finset Cell) (C : Finset CellSide) : Prop :=
  C ⊆ boundarySides A ∧ C.image (moveSide A Direction.left) = C

private def sidesWinding (C : Finset CellSide) (p : Cell) : ℤ :=
  ∑ s ∈ C, dualRay (dualCorner s) (dualEnd s) p

private theorem ends_cancel {A : Finset Cell} {C : Finset CellSide} (closed : ClosedSides A C) (p : Cell) :
    (∑ s ∈ C, rayEnd (dualEnd s) p) = ∑ s ∈ C, rayEnd (dualCorner s) p := by
  let f := moveSide A Direction.left
  have inj : Set.InjOn f C := by
    intro s hs t ht eq
    have es := moveSide_back A (mem_boundarySides.mp (closed.1 hs))
    have et := moveSide_back A (mem_boundarySides.mp (closed.1 ht))
    exact es.symm.trans ((congrArg (moveSide A Direction.right) eq).trans et)
  calc
    _ = ∑ s ∈ C, rayEnd (dualCorner (f s)) p := by
      apply Finset.sum_congr rfl
      intro s _
      exact congrArg (fun q => rayEnd q p) (moveSide_corner A s).symm
    _ = ∑ s ∈ C.image f, rayEnd (dualCorner s) p := (Finset.sum_image (f := fun s => rayEnd (dualCorner s) p) inj).symm
    _ = _ := by rw [show C.image f = C from closed.2]

private theorem reverse_cross (a b : Cell) {p q : Cell} (ne : p ≠ q) :
    orientedEdge a b p q = -orientedEdge a b q p := by
  unfold orientedEdge
  split_ifs <;> simp_all

private theorem sides_east (C : Finset CellSide) (p : Cell) :
    sidesWinding C p - sidesWinding C (Direction.east.step p) =
    (if (p,Direction.east)∈C then 1 else 0) - (if oppositeSide (p,.east)∈C then 1 else 0) := by
  rw [← cross_sum]
  simp only [sidesWinding,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro s _
  exact ray_east _ _ _ (side_adj s)

private theorem sides_north {A : Finset Cell} {C : Finset CellSide} (closed : ClosedSides A C) (p : Cell) :
    sidesWinding C p - sidesWinding C (Direction.north.step p) =
    (if (p,Direction.north)∈C then 1 else 0) - (if oppositeSide (p,.north)∈C then 1 else 0) := by
  rw [← cross_sum]
  have loc (s : CellSide) : dualRay (dualCorner s) (dualEnd s) p -
      dualRay (dualCorner s) (dualEnd s) (Direction.north.step p) =
      orientedEdge (dualCorner s) (dualEnd s) (dualCorner (p,.north)) (dualEnd (p,.north))
      + rayEnd (dualEnd s) p - rayEnd (dualCorner s) p := by
    change dualRay _ _ p - dualRay _ _ (p.1,p.2+1) = _
    rw [ray_north _ _ p (side_adj s)]
    rw [reverse_cross _ _ (p := (p.1-1,p.2)) (q := p) (by rintro h; have := congrArg Prod.fst h; dsimp at this; omega)]
    simp [dualCorner,dualEnd,Direction.left,Direction.corner]
  simp only [sidesWinding,← Finset.sum_sub_distrib]
  simp_rw [loc]
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,ends_cancel closed p]
  omega

private theorem sides_jump {A : Finset Cell} {C : Finset CellSide} (closed : ClosedSides A C) (t : CellSide) :
    sidesWinding C t.1 - sidesWinding C (t.2.step t.1) =
    (if t∈C then 1 else 0) - (if oppositeSide t∈C then 1 else 0) := by
  rcases t with ⟨⟨x,y⟩,d⟩
  cases d with
  | east => exact sides_east C _
  | north => exact sides_north closed _
  | west =>
    have h := sides_east C (x-1,y)
    by_cases hw : ((x,y),Direction.west) ∈ C <;> by_cases he : ((x-1,y),Direction.east) ∈ C <;>
      simpa [oppositeSide,Direction.step,Direction.opposite,neg_sub,hw,he] using congrArg Neg.neg h
  | south =>
    have h := sides_north closed (x,y-1)
    by_cases hs : ((x,y),Direction.south) ∈ C <;> by_cases hn : ((x,y-1),Direction.north) ∈ C <;>
      simpa [oppositeSide,Direction.step,Direction.opposite,neg_sub,hs,hn] using congrArg Neg.neg h

private theorem step_back (d : Direction) (p : Cell) : d.opposite.step (d.step p) = p := by
  rcases p with ⟨x,y⟩
  cases d <;> simp [Direction.opposite,Direction.step]

private theorem side_walk_constant {A E : Finset Cell} {C : Finset CellSide} (closed : ClosedSides A C)
    (internal : ∀ p ∈ E, ∀ d : Direction, d.step p ∈ E → (p,d) ∉ C)
    {a b : Cell} (w : Walk E a b) : sidesWinding C a = sidesWinding C b := by
  induction w with
  | nil => rfl
  | @snoc p q w e hq ih =>
    have unit : ∃ d : Direction, d.step p=q := by
      rcases e with rfl|rfl|rfl|rfl
      · exact ⟨.east,rfl⟩
      · exact ⟨.west,rfl⟩
      · exact ⟨.north,rfl⟩
      · exact ⟨.south,rfl⟩
    obtain ⟨d,rfl⟩ := unit
    have jump := sides_jump closed (p,d)
    have out := internal p w.end_mem d hq
    have back := internal _ hq d.opposite (by simpa [step_back] using w.end_mem)
    simpa [oppositeSide,out,back,ih,sub_eq_zero] using jump

/-- A closed selection of the oriented boundary of the first piece either
contains every edge facing the second piece, or contains none of them. -/
theorem interface_membership_constant {A : Finset Cell} {C : Finset CellSide} (closed : ClosedSides A C)
    (s t : CellSide) (inside : Walk A s.1 t.1)
    (outside : EmptyReach A (s.2.step s.1) (t.2.step t.1)) : s ∈ C ↔ t ∈ C := by
  obtain ⟨B,apart,⟨wb⟩⟩ := outside
  have inA (p : Cell) (_ : p ∈ A) (d : Direction) (hq : d.step p ∈ A) :
      (p,d) ∉ C := fun h => (mem_boundarySides.mp (closed.1 h)).2 hq
  have inB (p : Cell) (hp : p ∈ B) (d : Direction) : (p,d) ∉ C :=
    fun h => Finset.disjoint_left.mp apart hp (mem_boundarySides.mp (closed.1 h)).1
  have ha := side_walk_constant closed inA inside
  have hb := side_walk_constant closed (fun p hp d _ => inB p hp d) wb
  have js := sides_jump closed s
  have jt := sides_jump closed t
  have rs : oppositeSide s ∉ C := inB _ wb.start_mem _
  have rt : oppositeSide t ∉ C := inB _ wb.end_mem _
  rw [ha,hb] at js
  simp only [rs,ite_false,sub_zero] at js
  simp only [rt,ite_false,sub_zero] at jt
  by_cases hs : s∈C <;> by_cases ht : t∈C <;> simp_all

/-- Sides of a finite cell set lie on the same boundary circuit when the
two owners are connected inside and their neighbours are connected outside. -/
theorem same_circuit_of_paths {A : Finset Cell} (s t : CellSide)
    (inside : Walk A s.1 t.1) (outside : EmptyReach A (s.2.step s.1) (t.2.step t.1)) :
    ∃ n : ℕ, (moveSide A Direction.left)^[n] s = t := by
  classical
  let f := moveSide A Direction.left
  let C := (boundarySides A).filter fun q => ∃ n : ℕ, f^[n] s=q
  have sub : C ⊆ boundarySides A := Finset.filter_subset _ _
  have forward : C.image f ⊆ C := by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨bp,n,eq⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_filter.mpr ⟨mem_boundarySides.mpr
      (moveSide_valid _ (mem_boundarySides.mp bp) _ (.inl rfl)),n+1,?_⟩
    rw [Function.iterate_succ_apply',eq]
  have inject : Set.InjOn f C := by
    intro p hp q hq eq
    exact (moveSide_back _ (mem_boundarySides.mp (sub hp))).symm.trans
      ((congrArg (moveSide A Direction.right) eq).trans (moveSide_back _ (mem_boundarySides.mp (sub hq))))
  have closed : ClosedSides A C :=
    ⟨sub,Finset.eq_of_subset_of_card_le forward (Finset.card_image_of_injOn inject).ge⟩
  have absent : s.2.step s.1 ∉ A := by
    obtain ⟨_,apart,⟨w⟩⟩ := outside
    exact fun h => Finset.disjoint_left.mp apart w.start_mem h
  have hs : s ∈ C := Finset.mem_filter.mpr ⟨mem_boundarySides.mpr ⟨inside.start_mem,absent⟩,0,rfl⟩
  exact (Finset.mem_filter.mp ((interface_membership_constant closed s t inside outside).mp hs)).2

/-- Every edge shared by two admissible pieces occurs on one circuit of
the boundary of the first piece. The board may have holes or narrow branches. -/
theorem all_interface_sides_same_circuit (u : Split S) (s t : CellSide)
    (sa : s.1 ∈ u.first) (sb : s.2.step s.1 ∈ u.second)
    (ta : t.1 ∈ u.first) (tb : t.2.step t.1 ∈ u.second) :
    ∃ n : ℕ, (moveSide u.first Direction.left)^[n] s = t := by
  obtain ⟨w⟩ := u.connected_first _ sa _ ta
  exact same_circuit_of_paths s t w ⟨_,u.apart.symm,u.connected_second _ sb _ tb⟩

/-- A path between dual vertices with zero net crossing over every occupied
grid edge. In particular a route through one face has this property. -/
def OpenDualConnection (S : Finset Cell) (a b : Cell) : Prop :=
  ∃ E : Finset Cell, ∃ w : Walk E a b, ∀ t : CellSide,
    t.1 ∈ S → t.2.step t.1 ∈ S → w.traversals (dualCorner t) (dualEnd t) = 0

private theorem edgeSum_weaken {E F : Finset Cell} {a b : Cell} (w : Walk E a b) (sub : E ⊆ F)
    (f : Cell → Cell → ℤ) : (w.weaken sub).edgeSum f = w.edgeSum f := by
  induction w with
  | nil => rfl
  | snoc _ _ _ ih => simp only [Walk.weaken,Walk.edgeSum,ih]

private theorem edgeSum_append {E : Finset Cell} {a b c : Cell} (u : Walk E a b) (v : Walk E b c)
    (f : Cell → Cell → ℤ) : (u.append v).edgeSum f = u.edgeSum f + v.edgeSum f := by
  induction v with
  | nil => simp [Walk.append,Walk.edgeSum]
  | snoc _ _ _ ih => simp only [Walk.append,Walk.edgeSum,ih,add_assoc]

private theorem join_net {E F : Finset Cell} {a b : Cell} (u : Walk E a b) (v : Walk F b a) :
    ∃ w : Walk (E∪F) a a, ∀ p q, w.traversals p q = u.traversals p q + v.traversals p q := by
  refine ⟨(u.weaken Finset.subset_union_left).append (v.weaken Finset.subset_union_right),?_⟩
  intro p q
  simp [Walk.traversals,edgeSum_append,edgeSum_weaken]

private theorem sampled_walk {E : Finset Cell} (v : ℕ → Cell)
    (inside : ∀ i, v i ∈ E) (edge : ∀ i, Adjacent (v i) (v (i+1))) (n : ℕ) :
    ∃ w : Walk E (v 0) (v n), ∀ p q, w.traversals p q =
      ∑ i ∈ Finset.range n, orientedEdge (v i) (v (i+1)) p q := by
  induction n with
  | zero => exact ⟨.nil (inside 0),fun p q => by simp [Walk.traversals,Walk.edgeSum]⟩
  | succ n ih =>
    obtain ⟨w,hw⟩ := ih
    refine ⟨w.snoc (edge n) (inside _),?_⟩
    intro p q
    rw [Finset.sum_range_succ,← hw]
    rfl

private theorem traversal_swap {E : Finset Cell} {a b : Cell} (w : Walk E a b) (p q : Cell) (h : p≠q) :
    w.traversals p q = -w.traversals q p := by
  induction w with
  | nil => simp [Walk.traversals,Walk.edgeSum]
  | @snoc x y _ _ _ ih =>
    have edge := reverse_cross x y h
    simp only [Walk.traversals,Walk.edgeSum] at ih ⊢
    omega

private theorem walk_side_jump {E : Finset Cell} {a : Cell} (w : Walk E a a) (t : CellSide) :
    w.winding t.1 - w.winding (t.2.step t.1) = w.traversals (dualCorner t) (dualEnd t) := by
  rcases t with ⟨⟨x,y⟩,d⟩
  cases d with
  | east => exact w.winding_east _
  | north =>
    have h := w.winding_north (x,y)
    have swap := traversal_swap w (x-1,y) (x,y) (by simp)
    simpa [Direction.step,dualCorner,dualEnd,Direction.corner,Direction.left,swap] using h
  | west =>
    have h := w.winding_east (x-1,y)
    have swap := traversal_swap w (x-1,y-1) (x-1,y) (by simp)
    simpa [Direction.step,dualCorner,dualEnd,Direction.corner,Direction.left,swap,neg_sub] using congrArg Neg.neg h
  | south =>
    have h := w.winding_north (x,y-1)
    simpa [Direction.step,dualCorner,dualEnd,Direction.corner,Direction.left,neg_sub] using congrArg Neg.neg h

private theorem avoids_of_internal_zero {E A : Finset Cell} {o : Cell} (w : Walk E o o)
    (h : ∀ t : CellSide, t.1∈A → t.2.step t.1∈A → w.traversals (dualCorner t) (dualEnd t)=0) :
    AvoidsInternalEdges w A := by
  refine ⟨fun p hp hq => h (p,.east) hp hq,?_⟩
  intro p hp hq
  have zero := h (p,.north) hp hq
  have swap := traversal_swap w (p.1-1,p.2) p (by rintro eq; have := congrArg Prod.fst eq; dsimp at this; omega)
  change w.traversals p (p.1-1,p.2) = 0 at zero
  omega

/-- Two different oriented interface edges cannot both begin in the same
face of the board. The hypothesis only asks for an empty crossing count
along a dual path between their initial corners. -/
theorem interface_start_unique (u : Split S) (s t : CellSide)
    (sa : s.1∈u.first) (sb : s.2.step s.1∈u.second)
    (ta : t.1∈u.first) (tb : t.2.step t.1∈u.second)
    (face : OpenDualConnection S (dualCorner t) (dualCorner s)) : s=t := by
  classical
  by_contra ne
  let f := moveSide u.first Direction.left
  let seq (i : ℕ) := f^[i] s
  have start : seq 0 = s := rfl
  have next (i : ℕ) : seq (i+1) = f (seq i) := Function.iterate_succ_apply' f i s
  have mem (i : ℕ) : seq i ∈ boundarySides u.first := by
    induction i with
    | zero => exact mem_boundarySides.mpr ⟨sa,fun h => Finset.disjoint_left.mp u.apart h sb⟩
    | succ i ih =>
      rw [next]
      exact mem_boundarySides.mpr (moveSide_valid _ (mem_boundarySides.mp ih) _ (.inl rfl))
  have hits : ∃ n, seq n=t := all_interface_sides_same_circuit u s t sa sb ta tb
  let n := Nat.find hits
  have arrive : seq n=t := Nat.find_spec hits
  have positive : 0<n := by
    by_contra! h
    have hn : n=0 := by omega
    exact ne ((hn ▸ arrive) : seq 0=t)
  have before (i : ℕ) (hi : i<n) : seq i≠t := Nat.find_min hits hi
  let pts (i : ℕ) := dualCorner (seq i)
  have endpt (i : ℕ) : pts (i+1) = dualEnd (seq i) := by
    change dualCorner (seq (i+1))=_
    rw [next]
    exact moveSide_corner _ _
  obtain ⟨w,hw⟩ := sampled_walk (E := (boundarySides u.first).image dualCorner) pts
    (fun i => Finset.mem_image_of_mem _ (mem i)) (fun i => by rw [endpt]; exact side_adj (seq i)) n
  have access : OpenDualConnection S (pts n) (pts 0) := by
    change OpenDualConnection S (dualCorner (seq n)) (dualCorner (seq 0))
    rwa [arrive,start]
  obtain ⟨F,closePath,backZero⟩ := access
  obtain ⟨cycle,hcycle⟩ := join_net w closePath
  let count (g : CellSide) : ℤ := ∑ i ∈ Finset.range n, if seq i=g then (1:ℤ) else 0
  have counts (g : CellSide) (p : g.1∈S) (q : g.2.step g.1∈S) :
      cycle.traversals (dualCorner g) (dualEnd g) = count g - count (oppositeSide g) := by
    rw [hcycle,backZero g p q,add_zero,hw]
    unfold count
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [endpt]
    exact side_cross _ _
  have absent (g : CellSide) (bad : ¬isBoundarySide u.first g) : count g=0 := by
    apply Finset.sum_eq_zero
    intro i _
    have hi : seq i ≠ g := fun e => bad (e ▸ (mem_boundarySides.mp (mem i)))
    simp [hi]
  have internalA (g : CellSide) (p : g.1∈u.first) (q : g.2.step g.1∈u.first) :
      cycle.traversals (dualCorner g) (dualEnd g)=0 := by
    rw [counts g (u.of_first p) (u.of_first q),absent g (fun h => h.2 q),
      absent (oppositeSide g) (fun h => h.2 (by simpa [oppositeSide,step_back] using p)),sub_self]
  have internalB (g : CellSide) (p : g.1∈u.second) (q : g.2.step g.1∈u.second) :
      cycle.traversals (dualCorner g) (dualEnd g)=0 := by
    rw [counts g (u.of_second p) (u.of_second q),
      absent g (fun h => Finset.disjoint_left.mp u.apart h.1 p),
      absent (oppositeSide g) (fun h => Finset.disjoint_left.mp u.apart h.1 q),sub_self]
  obtain ⟨k,hk⟩ := common_interface_winding cycle u (avoids_of_internal_zero cycle internalA)
    (avoids_of_internal_zero cycle internalB)
  have single (g : CellSide) (a : g.1∈u.first) (b : g.2.step g.1∈u.second) : count g=k := by
    have jump := walk_side_jump cycle g
    rw [hk _ a _ b,counts g (u.of_first a) (u.of_second b),
      absent (oppositeSide g) (fun h => Finset.disjoint_left.mp u.apart h.1 b),sub_zero] at jump
    exact jump.symm
  have cs : 0<count s := by
    apply Finset.sum_pos'
    · intro i _; split <;> decide
    · exact ⟨0,Finset.mem_range.mpr positive,by simp [start]⟩
  have ct : count t=0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp [before i (Finset.mem_range.mp hi)]
  have sk := single s sa sb
  have tk := single t ta tb
  omega

/-- All oriented edges of the tour have the same face on their right.
A directed edge is used at most once. Bridges can be used in both directions. -/
structure BoundaryTour.TracesOneFace (t : BoundaryTour S) : Prop where
  sameFace : ∀ i < t.length, ∀ j < t.length, ∀ d e : Direction,
    d.step (t.vertex i) = t.vertex (i+1) → e.step (t.vertex j) = t.vertex (j+1) →
    OpenDualConnection S (dualCorner (t.vertex j,e)) (dualCorner (t.vertex i,d))
  once : ∀ i < t.length, ∀ j < t.length, ∀ d e : Direction,
    d.step (t.vertex i) = t.vertex (i+1) → e.step (t.vertex j) = t.vertex (j+1) →
    (t.vertex i,d) = (t.vertex j,e) → i=j

private def exits (c : ℕ → Bool) (n : ℕ) : Finset ℕ :=
  (Finset.range n).filter fun i => c i = true ∧ c (i+1) = false

private theorem changes_balance (c : ℕ → Bool) (n : ℕ) :
    changes c n + (c 0).toNat = 2*(exits c n).card + (c n).toNat := by
  induction n with
  | zero => simp [changes,exits]
  | succ n ih =>
    have fresh : n ∉ exits c n := by simp [exits]
    have ex : exits c (n+1) =
        if c n=true ∧ c (n+1)=false then insert n (exits c n) else exits c n := by
      simp [exits,Finset.range_add_one,Finset.filter_insert]
    cases a : c n <;> cases b : c (n+1) <;>
      simp [changes,ex,a,b,fresh] at ih ⊢ <;> omega

private theorem complement_changes {a b : ℕ → Bool} {n : ℕ} (h : ∀ i≤n, b i = !(a i)) :
    changes b n = changes a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have small := ih (fun i hi => h i (by omega))
    simp [changes,small,h n (by omega),h (n+1) le_rfl]

/-- Each connected bipartition changes colour at most twice along a tour
which traces one face. This includes boards with holes and repeated vertices. -/
theorem face_tour_at_most_two_changes (u : Split S) (t : BoundaryTour S) (face : t.TracesOneFace) :
    changes (t.colour u.first) t.length ≤ 2 ∧ changes (t.colour u.second) t.length ≤ 2 := by
  let c := t.colour u.first
  have cut {i : ℕ} (hi : i∈exits c t.length) :
      ∃ d : Direction, d.step (t.vertex i)=t.vertex (i+1) ∧
      t.vertex i∈u.first ∧ t.vertex (i+1)∈u.second := by
    obtain ⟨lt,a,b⟩ := Finset.mem_filter.mp hi
    have il := Finset.mem_range.mp lt
    have ha : t.vertex i∈u.first := by simpa [c,BoundaryTour.colour] using a
    have hb : t.vertex (i+1)∉u.first := by simpa [c,BoundaryTour.colour] using b
    have other : t.vertex (i+1)∈u.second := u.second_iff.mpr ⟨t.onBoard _ (by omega),hb⟩
    rcases t.step i il with eq|adj
    · exact (hb (eq ▸ ha)).elim
    · rcases adj with eq|eq|eq|eq
      · exact ⟨.east,eq.symm,ha,other⟩
      · exact ⟨.west,eq.symm,ha,other⟩
      · exact ⟨.north,eq.symm,ha,other⟩
      · exact ⟨.south,eq.symm,ha,other⟩
  have bound : (exits c t.length).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    have il := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have jl := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    obtain ⟨d,di,ai,bi⟩ := cut hi
    obtain ⟨e,ej,aj,bj⟩ := cut hj
    apply face.once i il j jl d e di ej
    apply interface_start_unique u (t.vertex i,d) (t.vertex j,e) ai (di.symm ▸ bi) aj (ej.symm ▸ bj)
    exact face.sameFace i il j jl d e di ej
  have closed : c t.length = c 0 := by simp [c,BoundaryTour.colour,t.closed]
  have bal := changes_balance c t.length
  rw [closed] at bal
  have boundFirst : changes c t.length ≤ 2 := by omega
  refine ⟨boundFirst,?_⟩
  rw [complement_changes (a := c) (b := t.colour u.second) (n := t.length) ?_]
  · exact boundFirst
  · intro i hi
    simp [c,BoundaryTour.colour,u.second_iff,t.onBoard i hi]

/-- Once an outer face tour covering the exposed sites is available, the
connectivity of its mixed colour follows without further assumptions on colour changes. -/
theorem outsideComponent_of_faceTour (u v : Split S) (hr : u.shift≠v.shift)
    {m M : ℤ} (supp : Support u v m M) (t : BoundaryTour S) (face : t.TracesOneFace)
    (base : t.vertex 0 ∈ u.second ∩ v.first)
    (visits : ∀ p ∈ u.first ∩ v.second, Exposed u v m M p → ∃ i ≤ t.length, t.vertex i = p) :
    ∃ L, OutsideComponent u v m M L :=
  outsideComponent_of_tour u v hr supp t base visits
    (face_tour_at_most_two_changes u t face).1 (face_tour_at_most_two_changes v t face).2

private theorem direction_adj (d : Direction) (p : Cell) : Adjacent p (d.step p) := by
  cases d <;> simp [Direction.step,Adjacent]

private theorem ray_from_extremum (f : Cell → ℤ) (d : Direction) (p : Cell)
    (grows : ∀ q, f q < f (d.step q)) (bound : ∀ q ∈ S, f q ≤ f p) :
    ExteriorCell S (d.step p) := by
  let ray (n : ℕ) := d.step^[n] (d.step p)
  have next (n : ℕ) : ray (n+1) = d.step (ray n) := Function.iterate_succ_apply' ..
  have increase (n : ℕ) : f p + 1 + n ≤ f (ray n) := by
    induction n with
    | zero => simpa [ray] using Int.add_one_le_iff.mpr (grows p)
    | succ n ih =>
      have h := grows (ray n)
      rw [next]
      push_cast
      omega
  have free (n : ℕ) : ray n ∉ S := by
    intro h
    have := bound (ray n) h
    have := increase n
    omega
  have reach (n : ℕ) : EmptyReach S (d.step p) (ray n) := by
    induction n with
    | zero => exact empty_refl (free 0)
    | succ n ih =>
      apply empty_snoc ih _ (free _)
      rw [next]
      exact direction_adj d _
  intro E
  let T := (insert p E).image f
  have hp : f p ∈ T := Finset.mem_image_of_mem _ (Finset.mem_insert_self ..)
  let N := T.max' ⟨_,hp⟩
  let n := (N-f p).toNat
  have big := increase n
  have fp := T.le_max' _ hp
  refine ⟨ray n,?_,reach n⟩
  intro h
  have := T.le_max' (f (ray n)) (Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem h))
  change f (ray n) ≤ N at this
  change f p ≤ N at fp
  have index : (n:ℤ)=N-f p := by dsimp only [n]; omega
  omega

private theorem growing_direction (f : Cell → ℤ) (a b : ℤ) (nonzero : a≠0 ∨ b≠0)
    (east : ∀ p, f (Direction.east.step p) = f p+a)
    (north : ∀ p, f (Direction.north.step p) = f p+b) :
    ∃ d : Direction, ∀ p, f p < f (d.step p) := by
  rcases nonzero with ha|hb
  · rcases lt_or_gt_of_ne ha with neg|pos
    · refine ⟨.west,fun p => ?_⟩
      have h := east (Direction.west.step p)
      simp [Direction.step] at h ⊢
      omega
    · exact ⟨.east,fun p => by rw [east]; omega⟩
  · rcases lt_or_gt_of_ne hb with neg|pos
    · refine ⟨.south,fun p => ?_⟩
      have h := north (Direction.south.step p)
      simp [Direction.step] at h ⊢
      omega
    · exact ⟨.north,fun p => by rw [north]; omega⟩

private theorem neighbor_at_extreme (f : Cell → ℤ) (a b : ℤ) (p : Cell) (nonzero : a≠0 ∨ b≠0)
    (east : ∀ x, f (Direction.east.step x)=f x+a) (north : ∀ x, f (Direction.north.step x)=f x+b)
    (extreme : (∀ x ∈ S, f x ≤ f p) ∨ (∀ x ∈ S, f p ≤ f x)) :
    ∃ q, Adjacent p q ∧ ExteriorCell S q := by
  rcases extreme with upper|lower
  · obtain ⟨d,grow⟩ := growing_direction f a b nonzero east north
    exact ⟨_,direction_adj d p,ray_from_extremum f d p grow upper⟩
  · obtain ⟨d,grow⟩ := growing_direction (fun x => -f x) (-a) (-b) (by simpa)
      (fun x => by simp [east,add_comm]) (fun x => by simp [north,add_comm])
    exact ⟨_,direction_adj d p,ray_from_extremum _ d p grow (fun x hx => neg_le_neg (lower x hx))⟩

/-- Every cell on one of the four oblique supporting lines has an
edge-adjacent empty route to infinity in the original, unrotated grid. -/
theorem exposed_iff_exterior_neighbor (u v : Split S) (hr : u.shift≠v.shift)
    {m M : ℤ} (s : Support u v m M) (p : Cell) :
    Exposed u v m M p ↔ ∃ q, Adjacent p q ∧ ExteriorCell S q := by
  refine ⟨?_,fun h => .inr (.inr (.inr (.inr h)))⟩
  let a := 2*(v.shift.1-u.shift.1)
  let b := 2*(v.shift.2-u.shift.2)
  have nonzero : a≠0 ∨ b≠0 := by
    by_contra! h
    apply hr
    apply Prod.ext <;> dsimp [a,b] at h <;> omega
  have x := neighbor_at_extreme (S := S) (axisX u.shift v.shift) a b p nonzero
    (fun q => by dsimp [axisX,Direction.step,a]; ring) (fun q => by dsimp [axisX,Direction.step,b]; ring)
  have y := neighbor_at_extreme (S := S) (axisY u.shift v.shift) (-b) a p
    (nonzero.elim Or.inr (fun v => Or.inl (neg_ne_zero.mpr v)))
    (fun q => by dsimp [axisY,Direction.step,b]; ring) (fun q => by dsimp [axisY,Direction.step,a]; ring)
  rintro (left|right|bottom|top|h)
  · exact x (.inr (fun q hq => left.symm ▸ (s.bounds q hq).1))
  · exact x (.inl (fun q hq => right.symm ▸ (s.bounds q hq).2.1))
  · exact y (.inr (fun q hq => bottom.symm ▸ (s.bounds q hq).2.2.1))
  · exact y (.inl (fun q hq => top.symm ▸ (s.bounds q hq).2.2.2))
  · exact h

/-! ## The original grid graph on a doubled grid -/

inductive GridSite | vertex | horizontal | vertical | face deriving DecidableEq

def gridPoint (k : GridSite) (p : Cell) : Cell :=
  match k with
  | .vertex => (2*p.1,2*p.2)
  | .horizontal => (2*p.1+1,2*p.2)
  | .vertical => (2*p.1,2*p.2+1)
  | .face => (2*p.1+1,2*p.2+1)

def coarseCell (p : Cell) : Cell := (p.1/2,p.2/2)

private theorem pixels_equal (k l : GridSite) (p q : Cell) :
    gridPoint k p = gridPoint l q ↔ k=l ∧ p=q := by
  rcases p with ⟨x,y⟩
  rcases q with ⟨u,v⟩
  cases k <;> cases l <;> simp [gridPoint] <;> omega

private theorem is_pixel (z : Cell) : ∃ k p, z = gridPoint k p := by
  rcases z with ⟨x,y⟩
  have parity (i : ℤ) : ∃ j, i=2*j ∨ i=2*j+1 := ⟨i/2,by omega⟩
  obtain ⟨i,rfl|rfl⟩ := parity x <;> obtain ⟨j,rfl|rfl⟩ := parity y
  · exact ⟨.vertex,(i,j),rfl⟩
  · exact ⟨.vertical,(i,j),rfl⟩
  · exact ⟨.horizontal,(i,j),rfl⟩
  · exact ⟨.face,(i,j),rfl⟩

def doubledBoard (S : Finset Cell) : Finset Cell :=
  S.image (gridPoint .vertex) ∪
  (S.filter fun p => Direction.east.step p ∈ S).image (gridPoint .horizontal) ∪
  (S.filter fun p => Direction.north.step p ∈ S).image (gridPoint .vertical)

theorem mem_doubledBoard (S : Finset Cell) (k : GridSite) (p : Cell) :
    gridPoint k p ∈ doubledBoard S ↔ match k with
    | .vertex => p∈S
    | .horizontal => p∈S ∧ Direction.east.step p ∈ S
    | .vertical => p∈S ∧ Direction.north.step p ∈ S
    | .face => False := by
  cases k <;> simp [doubledBoard,Finset.mem_image,pixels_equal]

private theorem mid_mem (S : Finset Cell) (d : Direction) (p : Cell) :
    d.step (gridPoint .vertex p)∈doubledBoard S ↔ p∈S ∧ d.step p∈S := by
  rcases p with ⟨x,y⟩
  cases d with
  | east => exact mem_doubledBoard S .horizontal _
  | north => exact mem_doubledBoard S .vertical _
  | west =>
    have e : Direction.west.step (gridPoint .vertex (x,y)) = gridPoint .horizontal (x-1,y) := by
      apply Prod.ext <;> dsimp [Direction.step,gridPoint]
      omega
    rw [e,mem_doubledBoard]
    simp [Direction.step, and_comm]
  | south =>
    have e : Direction.south.step (gridPoint .vertex (x,y)) = gridPoint .vertical (x,y-1) := by
      apply Prod.ext <;> dsimp [Direction.step,gridPoint]
      omega
    rw [e,mem_doubledBoard]
    simp [Direction.step, and_comm]

private theorem full_step (d : Direction) (p : Cell) :
    d.step (d.step (gridPoint .vertex p)) = gridPoint .vertex (d.step p) := by
  rcases p with ⟨x,y⟩
  cases d <;> apply Prod.ext <;> dsimp [Direction.step,gridPoint] <;> omega

private theorem unit_direction {p q : Cell} (h : Adjacent p q) : ∃ d : Direction, d.step p=q := by
  rcases h with rfl|rfl|rfl|rfl
  · exact ⟨.east,rfl⟩
  · exact ⟨.west,rfl⟩
  · exact ⟨.north,rfl⟩
  · exact ⟨.south,rfl⟩

private theorem double_path {E : Finset Cell} {p q : Cell} (w : Walk E p q) :
    Nonempty (Walk (doubledBoard E) (gridPoint .vertex p) (gridPoint .vertex q)) := by
  induction w with
  | nil h => exact ⟨.nil ((mem_doubledBoard ..).mpr h)⟩
  | @snoc a b v e hb ih =>
    obtain ⟨d,rfl⟩ := unit_direction e
    obtain ⟨walk⟩ := ih
    have first := walk.snoc (direction_adj d _) ((mid_mem E d a).mpr ⟨v.end_mem,hb⟩)
    exact ⟨first.snoc (full_step d a ▸ direction_adj d _) ((mem_doubledBoard ..).mpr hb)⟩

private theorem double_empty {p q : Cell} (h : EmptyReach S p q) :
    EmptyReach (doubledBoard S) (gridPoint .vertex p) (gridPoint .vertex q) := by
  obtain ⟨U,apart,⟨w⟩⟩ := h
  induction w with
  | nil h => exact empty_refl (fun k => Finset.disjoint_left.mp apart h ((mem_doubledBoard ..).mp k))
  | @snoc a b v e hb ih =>
    obtain ⟨d,rfl⟩ := unit_direction e
    have free : d.step a∉S := fun k => Finset.disjoint_left.mp apart hb k
    have mid := empty_snoc ih (direction_adj d _) (fun k => free ((mid_mem S d a).mp k).2)
    exact empty_snoc mid (full_step d a ▸ direction_adj d _) (fun k => free ((mem_doubledBoard ..).mp k))

private theorem reverse_native (d : Direction) (p : Cell) : d.opposite.step (d.step p) = p := by
  rcases p with ⟨x,y⟩
  cases d <;> simp [Direction.opposite,Direction.step]

private theorem half_shift (d e : Direction) (p : Cell) :
    d.step (e.step p) = e.step (d.step p) := by
  rcases p with ⟨x,y⟩
  cases d <;> cases e <;> simp [Direction.step]

private theorem tangent_turn (d : Direction) : d.left.opposite.left=d := by cases d <;> rfl

private theorem tangent_right (d : Direction) : d.left.right=d := by cases d <;> rfl

private theorem label_direction {d e : Direction} (p : Cell) (h : d.step p=e.step p) : d=e := by
  rcases p with ⟨x,y⟩
  cases d <;> cases e <;> simp [Direction.step] at h ⊢ <;> omega

private theorem step_distinct (d : Direction) (p : Cell) : d.step p ≠ p := by
  rcases p with ⟨x,y⟩
  cases d <;> simp [Direction.step]

private theorem doubled_side_cases (S : Finset Cell) (z : Cell) (d : Direction)
    (inside : z∈doubledBoard S) (outside : d.step z∉doubledBoard S) :
    (∃ p∈S, z=gridPoint .vertex p) ∨ (∃ p∈S, d.left.step p∈S ∧ z=d.left.step (gridPoint .vertex p)) := by
  obtain ⟨k,⟨x,y⟩,rfl⟩ := is_pixel z
  cases k with
  | vertex => exact .inl ⟨_,(mem_doubledBoard ..).mp inside,rfl⟩
  | face => exact ((mem_doubledBoard ..).mp inside).elim
  | horizontal =>
    obtain ⟨hp,hq⟩ := (mem_doubledBoard ..).mp inside
    have node0 := (mem_doubledBoard S .vertex (x,y)).mpr hp
    have node1 := (mem_doubledBoard S .vertex (x+1,y)).mpr hq
    cases d with
    | east =>
      exfalso
      apply outside
      convert node1 using 1
      apply Prod.ext <;> dsimp [gridPoint,Direction.step]
      omega
    | west =>
      exfalso; apply outside; simpa [gridPoint,Direction.step] using node0
    | south => exact .inr ⟨_,hp,hq,rfl⟩
    | north =>
      refine .inr ⟨(x+1,y),hq,by simpa [Direction.left,Direction.step] using hp,?_⟩
      apply Prod.ext <;> dsimp [gridPoint,Direction.left,Direction.step]
      omega
  | vertical =>
    obtain ⟨hp,hq⟩ := (mem_doubledBoard ..).mp inside
    have node0 := (mem_doubledBoard S .vertex (x,y)).mpr hp
    have node1 := (mem_doubledBoard S .vertex (x,y+1)).mpr hq
    cases d with
    | north =>
      exfalso
      apply outside
      convert node1 using 1
      apply Prod.ext <;> dsimp [gridPoint,Direction.step]
      omega
    | south =>
      exfalso; apply outside; simpa [gridPoint,Direction.step] using node0
    | east => exact .inr ⟨_,hp,hq,rfl⟩
    | west =>
      refine .inr ⟨(x,y+1),hq,by simpa [Direction.left,Direction.step] using hp,?_⟩
      apply Prod.ext <;> dsimp [gridPoint,Direction.left,Direction.step]
      omega

private def nativeLabel (s : CellSide) : Cell :=
  if s.1.1 % 2 = 0 ∧ s.1.2 % 2 = 0 then coarseCell s.1 else coarseCell (s.2.right.step s.1)

private theorem node_label (d : Direction) (p : Cell) : nativeLabel (gridPoint .vertex p,d) = p := by
  rcases p with ⟨x,y⟩
  simp [nativeLabel,gridPoint,coarseCell]

private theorem mid_label (d : Direction) (p : Cell) :
    nativeLabel (d.left.step (gridPoint .vertex p),d)=p := by
  rcases p with ⟨x,y⟩
  cases d <;> apply Prod.ext <;> simp [nativeLabel,gridPoint,coarseCell,Direction.left,Direction.right,Direction.step]

private theorem mid_face (d : Direction) (p : Cell) :
    coarseCell (d.step (d.left.step (gridPoint .vertex p))) = dualCorner (p,d.left) := by
  rcases p with ⟨x,y⟩
  cases d <;> apply Prod.ext <;>
    dsimp [gridPoint,coarseCell,dualCorner,Direction.corner,Direction.left,Direction.step] <;> omega

private theorem diag_empty (S : Finset Cell) (d : Direction) (p : Cell) :
    d.step (d.left.step (gridPoint .vertex p)) ∉ doubledBoard S := by
  suffices ∃ q, d.step (d.left.step (gridPoint .vertex p)) = gridPoint .face q by
    obtain ⟨q,eq⟩ := this
    rw [eq]; exact (mem_doubledBoard S .face q).not.mpr id
  rcases p with ⟨x,y⟩
  cases d with
  | east => exact ⟨(x,y),rfl⟩
  | north => exact ⟨(x-1,y),Prod.ext (by dsimp [gridPoint,Direction.left,Direction.step]; omega) rfl⟩
  | west => exact ⟨(x-1,y-1),Prod.ext (by dsimp [gridPoint,Direction.left,Direction.step]; omega)
      (by dsimp [gridPoint,Direction.left,Direction.step]; omega)⟩
  | south => exact ⟨(x,y-1),Prod.ext rfl (by dsimp [gridPoint,Direction.left,Direction.step]; omega)⟩

private theorem move_node_label (S : Finset Cell) (p : Cell) (d : Direction) :
    nativeLabel (moveSide (doubledBoard S) Direction.left (gridPoint .vertex p,d)) = p := by
  by_cases h : d.left.step (gridPoint .vertex p) ∈ doubledBoard S <;>
    simp [moveSide,h,diag_empty,node_label,mid_label]

private theorem move_mid_label (S : Finset Cell) (p : Cell) (d : Direction) (next : d.left.step p∈S) :
    nativeLabel (moveSide (doubledBoard S) Direction.left (d.left.step (gridPoint .vertex p),d)) = d.left.step p := by
  have node := (mem_doubledBoard S .vertex _).mpr next
  by_cases h : d.step (gridPoint .vertex (d.left.step p))∈doubledBoard S
  · simp only [moveSide,full_step,node,h,not_true_eq_false,ite_false]
    simpa only [tangent_turn] using mid_label d.left.opposite (d.left.step p)
  · simp [moveSide,full_step,node,h,node_label]

private def outsidePixel (s : CellSide) : Cell := s.2.step s.1

private theorem empty_edge {T : Finset Cell} {a b : Cell} (ha : a∉T) (hb : b∉T) (e : Adjacent a b) :
    EmptyReach T a b := empty_snoc (empty_refl ha) e hb

private theorem outside_step (S : Finset Cell) (s : CellSide) (hs : isBoundarySide (doubledBoard S) s) :
    EmptyReach (doubledBoard S) (outsidePixel s) (outsidePixel (moveSide (doubledBoard S) Direction.left s)) := by
  rcases s with ⟨z,d⟩
  rcases hs with ⟨inside,outside⟩
  change z ∈ doubledBoard S at inside
  change d.step z ∉ doubledBoard S at outside
  by_cases near : d.left.step z ∈ doubledBoard S
  · by_cases across : d.step (d.left.step z) ∈ doubledBoard S
    · have eq : d.left.opposite.step (d.step (d.left.step z))=d.step z := by
        rw [half_shift d d.left,reverse_native]
      simpa [moveSide,outsidePixel,near,across,eq] using empty_refl outside
    · simp only [moveSide,outsidePixel,near,across,not_true_eq_false,ite_false,not_false_eq_true,ite_true]
      exact empty_edge outside across (by rw [half_shift d d.left]; exact direction_adj d.left _)
  · have gap : d.step (d.left.step z) ∉ doubledBoard S := by
      rcases doubled_side_cases S z d inside outside with ⟨p,_,rfl⟩ | ⟨p,_,hp,rfl⟩
      · exact diag_empty S d p
      · exact (near (full_step d.left p ▸ (mem_doubledBoard ..).mpr hp)).elim
    simp [moveSide,outsidePixel,near]
    have a := empty_edge outside gap (by rw [half_shift d d.left]; exact direction_adj d.left _)
    exact empty_snoc a (adjacent_reverse (direction_adj d _)) near

private theorem coarse_step {p q : Cell} (edge : Adjacent p q) :
    coarseCell p=coarseCell q ∨ Adjacent (coarseCell p) (coarseCell q) := by
  rcases p with ⟨x,y⟩
  rcases edge with rfl|rfl|rfl|rfl <;> simp [coarseCell,Adjacent] <;> omega

private theorem edge_barrier {p q : Cell} (edge : Adjacent p q) (g : CellSide)
    (hFrom : coarseCell p=dualCorner g) (toEdge : coarseCell q=dualEnd g) :
    p=gridPoint .vertex g.1 ∨ p=gridPoint .vertex (g.2.step g.1) ∨ p=g.2.step (gridPoint .vertex g.1) ∨
    q=gridPoint .vertex g.1 ∨ q=gridPoint .vertex (g.2.step g.1) ∨ q=g.2.step (gridPoint .vertex g.1) := by
  rcases g with ⟨⟨a,b⟩,d⟩
  rcases p with ⟨x,y⟩
  rcases edge with rfl|rfl|rfl|rfl <;> cases d <;>
    simp [coarseCell,gridPoint,dualCorner,dualEnd,Direction.step,Direction.left,Direction.corner] at hFrom toEdge ⊢ <;> omega

private theorem free_cross {S : Finset Cell} {p q : Cell} (edge : Adjacent p q)
    (fp : p∉doubledBoard S) (fq : q∉doubledBoard S) (g : CellSide)
    (a : g.1∈S) (b : g.2.step g.1∈S) :
    orientedEdge (coarseCell p) (coarseCell q) (dualCorner g) (dualEnd g) = 0 := by
  have block {r t : Cell} (e : Adjacent r t) (fr : r∉doubledBoard S) (ft : t∉doubledBoard S)
      (h : coarseCell r=dualCorner g ∧ coarseCell t=dualEnd g) : False := by
    have ha := (mem_doubledBoard S .vertex _).mpr a
    have hb := (mem_doubledBoard S .vertex _).mpr b
    have hm := (mid_mem S g.2 g.1).mpr ⟨a,b⟩
    rcases edge_barrier e g h.1 h.2 with eq|eq|eq|eq|eq|eq
    · exact fr (eq.symm ▸ ha)
    · exact fr (eq.symm ▸ hb)
    · exact fr (eq.symm ▸ hm)
    · exact ft (eq.symm ▸ ha)
    · exact ft (eq.symm ▸ hb)
    · exact ft (eq.symm ▸ hm)
  have forward : ¬(coarseCell p=dualCorner g ∧ coarseCell q=dualEnd g) := block edge fp fq
  have rev : ¬(coarseCell p=dualEnd g ∧ coarseCell q=dualCorner g) :=
    fun h => block (adjacent_reverse edge) fq fp ⟨h.2,h.1⟩
  simp [orientedEdge,forward,rev]

private theorem project_empty {S : Finset Cell} {p q : Cell} (h : EmptyReach (doubledBoard S) p q) :
    OpenDualConnection S (coarseCell p) (coarseCell q) := by
  obtain ⟨V,disj,⟨w⟩⟩ := h
  refine ⟨V.image coarseCell,?_⟩
  induction w with
  | nil hp =>
    exact ⟨.nil (Finset.mem_image_of_mem _ hp),fun _ _ _ => rfl⟩
  | @snoc a b old e hb ih =>
    obtain ⟨path,avoid⟩ := ih
    rcases coarse_step e with eq|adj
    · rw [← eq]; exact ⟨path,avoid⟩
    · refine ⟨path.snoc adj (Finset.mem_image_of_mem _ hb),?_⟩
      intro g ga gb
      change path.traversals (dualCorner g) (dualEnd g) + orientedEdge _ _ _ _=0
      rw [avoid g ga gb,free_cross e (Finset.disjoint_left.mp disj old.end_mem)
        (Finset.disjoint_left.mp disj hb) g ga gb,add_zero]

private theorem projected_side_step (S : Finset Cell) {s : CellSide} (hs : isBoundarySide (doubledBoard S) s) :
    nativeLabel s∈S ∧
    (nativeLabel s=nativeLabel (moveSide (doubledBoard S) Direction.left s) ∨
      Adjacent (nativeLabel s) (nativeLabel (moveSide (doubledBoard S) Direction.left s))) ∧
    ∀ d : Direction, d.step (nativeLabel s) = nativeLabel (moveSide (doubledBoard S) Direction.left s) →
      s=(d.step (gridPoint .vertex (nativeLabel s)),d.right) ∧ coarseCell (outsidePixel s)=dualCorner (nativeLabel s,d) := by
  rcases s with ⟨z,e⟩
  rcases doubled_side_cases S z e hs.1 hs.2 with ⟨p,hp,rfl⟩|⟨p,hp,hq,rfl⟩
  · simp only [node_label,move_node_label]
    exact ⟨hp,.inl trivial,fun d eq => (step_distinct d p eq).elim⟩
  · simp only [mid_label,move_mid_label S p e hq]
    refine ⟨hp,.inr (direction_adj e.left p),?_⟩
    intro d eq
    obtain rfl := label_direction p eq
    exact ⟨by rw [tangent_right],mid_face _ _⟩

private theorem exterior_free {x : Cell} (h : ExteriorCell S x) : x∉S := by
  obtain ⟨_,_,_,disj,⟨w⟩⟩ := h ∅
  exact Finset.disjoint_left.mp disj w.start_mem

private theorem outside_node_connection (S : Finset Cell) (d : Direction) (p : Cell) (h : d.step p∉S) :
    EmptyReach (doubledBoard S) (outsidePixel (gridPoint .vertex p,d)) (gridPoint .vertex (d.step p)) :=
  empty_edge (fun k => h ((mid_mem S d p).mp k).2) (fun k => h ((mem_doubledBoard ..).mp k))
    (full_step d p ▸ direction_adj d _)

/-- Every finite side-connected board has a closed exterior face tour through
all cells with an exterior neighbour. It may start at any one of those cells. -/
theorem exterior_face_tour (S : Finset Cell) (connected : Connected S) (p : Cell) (hp : p∈S)
    (exposed : ∃ q, Adjacent p q ∧ ExteriorCell S q) :
    ∃ t : BoundaryTour S, t.TracesOneFace ∧ t.vertex 0=p ∧
      ∀ a∈S, (∃ b, Adjacent a b ∧ ExteriorCell S b) → ∃ i≤t.length, t.vertex i=a := by
  obtain ⟨q,pq,ext⟩ := exposed
  obtain ⟨d₀,rfl⟩ := unit_direction pq
  let T := doubledBoard S
  let s₀ : boundarySides T := ⟨(gridPoint .vertex p,d₀),mem_boundarySides.mpr ⟨(mem_doubledBoard S .vertex p).mpr hp,
    fun m => exterior_free ext ((mid_mem S d₀ p).mp m).2⟩⟩
  let f := nextBoundarySide T
  let raw (i : ℕ) := (f^[i] s₀).val
  let pointAt (i : ℕ) := nativeLabel (raw i)
  let n := Function.minimalPeriod f s₀
  have future : Function.IsPeriodicPt f n s₀ := Function.isPeriodicPt_minimalPeriod _ _
  have pos : 0<n := Function.minimalPeriod_pos_of_mem_periodicPts (boundary_side_returns T s₀)
  have step (i : ℕ) : raw (i+1) = moveSide T Direction.left (raw i) := by
    unfold raw
    rw [Function.iterate_succ_apply']
    rfl
  have raw_iter (i : ℕ) : raw i = (moveSide T Direction.left)^[i] s₀.val := by
    induction i with
    | zero => rfl
    | succ i ih => rw [step,Function.iterate_succ_apply',ih]
  have valid (i : ℕ) : isBoundarySide T (raw i) := mem_boundarySides.mp (f^[i] s₀).property
  have site (i : ℕ) : pointAt i ∈ S ∧ (pointAt i=pointAt (i+1) ∨ Adjacent (pointAt i) (pointAt (i+1))) ∧
      ∀ d : Direction, d.step (pointAt i)=pointAt (i+1) →
        raw i=(d.step (gridPoint .vertex (pointAt i)),d.right) ∧
        coarseCell (outsidePixel (raw i)) = dualCorner (pointAt i,d) := by
    simpa only [pointAt,step] using projected_side_step S (valid i)
  let t : BoundaryTour S := {
    length := n, vertex := pointAt,
    closed := congrArg (fun a : boundarySides T => nativeLabel a.val) future.eq,
    step := fun i _ => (site i).2.1,
    onBoard := fun i _ => (site i).1 }
  have away (i : ℕ) : EmptyReach T (outsidePixel (raw 0)) (outsidePixel (raw i)) := by
    induction i with
    | zero => exact empty_refl (valid 0).2
    | succ i ih =>
      rw [step]
      exact empty_trans ih (outside_step S _ (valid i))
  refine ⟨t,⟨?_,?_⟩,node_label d₀ p,?_⟩
  · intro i _ j _ d e hi hj
    rw [← ((site i).2.2 d hi).2,← ((site j).2.2 e hj).2]
    exact project_empty (empty_trans (empty_reverse (away j)) (away i))
  · intro i hi j hj d e li lj eq
    have same := congrArg (fun a : CellSide => (a.2.step (gridPoint .vertex a.1),a.2.right)) eq
    apply Function.iterate_injOn_Iio_minimalPeriod (f := f) (x := s₀) hi hj
    apply Subtype.ext
    exact ((site i).2.2 d li).1.trans (same.trans ((site j).2.2 e lj).1.symm)
  · intro a ha visit
    obtain ⟨b,edge,ex⟩ := visit
    obtain ⟨d,rfl⟩ := unit_direction edge
    obtain ⟨nativePath⟩ := connected p hp a ha
    obtain ⟨inner⟩ := double_path nativePath
    have first := outside_node_connection S d₀ p (exterior_free ext)
    have last := outside_node_connection S d a (exterior_free ex)
    have outer := empty_trans first (empty_trans (double_empty (exterior_connected ext ex)) (empty_reverse last))
    obtain ⟨j,hit⟩ := same_circuit_of_paths (gridPoint .vertex p,d₀) (gridPoint .vertex a,d) inner outer
    refine ⟨j%n,(Nat.mod_lt _ pos).le,?_⟩
    have modRaw : raw (j%n)=raw j := congrArg Subtype.val (future.iterate_mod_apply j)
    change nativeLabel (raw (j%n))=a
    rw [modRaw,raw_iter,show s₀.val=(gridPoint .vertex p,d₀) from rfl,hit,node_label]

/-- The mixed colour has a component containing every exposed site.
No exterior-access or face-order condition remains among the assumptions. -/
theorem outsideComponent_exists (u v : Split S) (hn : ¬SamePartition u v) (hr : u.shift≠v.shift)
    {m M : ℤ} (supp : Support u v m M) : ∃ L, OutsideComponent u v m M L := by
  obtain ⟨z,hz,left⟩ := supp.left
  have coreZ := (support_sides u v hr supp hz).2 (.inl left)
  obtain ⟨first,second⟩ := ((mem_core v u z).mp coreZ).1
  have ext := (exposed_iff_exterior_neighbor u v hr supp z).mp (.inl left)
  obtain ⟨t,face,base,covers⟩ := exterior_face_tour S (connected_of_different_partitions u v hn) z hz ext
  apply outsideComponent_of_faceTour u v hr supp t face (base.symm ▸ Finset.mem_inter.mpr ⟨second,first⟩)
  intro q hq e
  exact covers q (u.of_first (Finset.mem_inter.mp hq).1) ((exposed_iff_exterior_neighbor u v hr supp q).mp e)

/-- Any putative pair of different dissections yields a connected protected
region, without assuming either exterior-component assertion. -/
theorem protected_region_exists (u v : Split S) (hn : ¬SamePartition u v) (hr : u.shift≠v.shift)
    {m M : ℤ} (supp : Support u v m M) :
    ∃ L U, OutsideComponent u v m M L ∧ ProtectedRegion u v L U := by
  obtain ⟨L,outL⟩ := outsideComponent_exists u v hn hr supp
  have reverse : ¬SamePartition v u := by
    rintro (⟨a,b⟩|⟨a,b⟩)
    · exact hn (.inl ⟨a.symm,b.symm⟩)
    · exact hn (.inr ⟨b.symm,a.symm⟩)
  obtain ⟨F,outF⟩ := outsideComponent_exists v u reverse hr.symm supp.swap
  obtain ⟨U,hU⟩ := protected_of_outside_components u v hn hr supp outL outF
  exact ⟨L,U,outL,hU⟩

/-- The protected region and the supporting square are consequences of the
sole assumption that the two legal splits differ. It contains the right and
bottom support cells and their half-turn partners. -/
theorem distinct_splits_force_protected_region (u v : Split S) (hn : ¬SamePartition u v) :
    ∃ m M L U, Support u v m M ∧ OutsideComponent u v m M L ∧ ProtectedRegion u v L U ∧
      ∀ p∈S, (axisX u.shift v.shift p=M ∨ axisY u.shift v.shift p=m) →
      p∈U ∧ paired u.shift v.shift p∈U := by
  have hr : u.shift≠v.shift := fun eq => hn (.inl (uniqueness_same_center u v (congrArg twiceCenter eq)))
  obtain ⟨m,M,supp⟩ := support_exists u v hr
  obtain ⟨L,U,outside,hU⟩ := protected_region_exists u v hn hr supp
  refine ⟨m,M,L,U,supp,outside,hU,?_⟩
  intro p hp side
  have k := (support_sides u v hr supp hp).1 side
  have l := outside.2 p (Finset.mem_inter.mpr ((mem_core u v p).mp k).1)
    (side.elim (fun x => .inr (.inl x)) (fun y => .inr (.inr (.inl y))))
  have h := hU.contains (Finset.mem_inter.mpr ⟨k,l⟩)
  exact ⟨h,hU.invariant ▸ Finset.mem_image_of_mem _ h⟩

/-! ## Filling bounded holes before packing -/

/-- Integer maximum-norm radius measured in doubled coordinates. -/
def boxRadius (c p : Cell) : ℤ := max |2*p.1-c.1| |2*p.2-c.2|

private theorem boxRadius_quarter (t p : Cell) : boxRadius (twiceCenter t) (quarter t p) = boxRadius (twiceCenter t) p := by
  have hx : 2*(quarter t p).1-(twiceCenter t).1 = -(2*p.2-(twiceCenter t).2) := by dsimp [quarter,twiceCenter]; omega
  have hy : 2*(quarter t p).2-(twiceCenter t).2 = 2*p.1-(twiceCenter t).1 := by dsimp [quarter,twiceCenter]; omega
  unfold boxRadius
  rw [hx,hy,abs_neg,max_comm]

private theorem farthest_exterior (U : Finset Cell) (c p : Cell) (empty : p∉U)
    (bound : ∀ x∈U, boxRadius c x≤boxRadius c p) : ExteriorCell U p := by
  have axes (x : Cell) (hx : x∈U) :
      |2*x.1-c.1|≤boxRadius c p ∧ |2*x.2-c.2|≤boxRadius c p :=
    ⟨(le_max_left ..).trans (bound x hx),(le_max_right ..).trans (bound x hx)⟩
  have next : ∃ q, Adjacent p q ∧ ExteriorCell U q := by
    rcases le_total |2*p.2-c.2| |2*p.1-c.1| with dom|dom
    · apply neighbor_at_extreme Prod.fst 1 0 p (.inl one_ne_zero) (fun _ => rfl) (fun _ => by simp [Direction.step])
      have rad : boxRadius c p=|2*p.1-c.1| := max_eq_left dom
      rcases le_total 0 (2*p.1-c.1) with sign|sign
      · left; intro x hx
        have h := (axes x hx).1; rw [rad,abs_of_nonneg sign] at h
        have upper := (abs_le.mp h).2
        omega
      · right; intro x hx
        have h := (axes x hx).1; rw [rad,abs_of_nonpos sign] at h
        have lower := (abs_le.mp h).1
        omega
    · apply neighbor_at_extreme Prod.snd 0 1 p (.inr one_ne_zero) (fun _ => by simp [Direction.step]) (fun _ => rfl)
      have rad : boxRadius c p=|2*p.2-c.2| := max_eq_right dom
      rcases le_total 0 (2*p.2-c.2) with sign|sign
      · left; intro x hx
        have h := (axes x hx).2; rw [rad,abs_of_nonneg sign] at h
        have upper := (abs_le.mp h).2
        omega
      · right; intro x hx
        have h := (axes x hx).2; rw [rad,abs_of_nonpos sign] at h
        have lower := (abs_le.mp h).1
        omega
  obtain ⟨q,pq,ex⟩ := next
  exact exterior_of_reach (empty_edge empty (exterior_free ex) pq) ex

/-- Two disjoint, quarter-turn copies of one connected shape each lie in
the unbounded empty component of the other copy. -/
theorem quarter_copies_exterior (U : Finset Cell) (t : Cell) (conn : Connected U)
    (apart : Disjoint U (U.image (quarter t))) {p : Cell} (hp : p∈U) :
    ExteriorCell U (quarter t p) ∧ ExteriorCell (U.image (quarter t)) p := by
  let c := twiceCenter t
  let T := U.image (boxRadius c)
  have non : T.Nonempty := ⟨_,Finset.mem_image_of_mem _ hp⟩
  obtain ⟨a,ha,hi⟩ := Finset.mem_image.mp (T.max'_mem non)
  have bound (x : Cell) (hx : x∈U) : boxRadius c x≤boxRadius c a :=
    hi.symm ▸ T.le_max' _ (Finset.mem_image_of_mem _ hx)
  obtain ⟨w⟩ := conn p hp a ha
  have rot (x : Cell) : boxRadius c (quarter t x)=boxRadius c x := boxRadius_quarter ..
  have out₁ := farthest_exterior U c (quarter t a)
    (fun h => Finset.disjoint_left.mp apart h (Finset.mem_image_of_mem _ ha)) (by rw [rot]; exact bound)
  have out₂ := farthest_exterior (U.image (quarter t)) c a (Finset.disjoint_left.mp apart ha) (by
    intro x hx
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hx
    rw [rot]
    exact bound b hb)
  exact ⟨exterior_of_reach ⟨_,apart.symm,⟨w.mapCells _ (quarter_adj _)⟩⟩ out₁,
    exterior_of_reach ⟨_,apart,⟨w⟩⟩ out₂⟩

/-- Filling all bounded empty components of a cell set. -/
def holeFill (U : Finset Cell) : Set Cell := {p | ¬ExteriorCell U p}

private theorem fills_disjoint_of_exterior {U V : Finset Cell} (non : U.Nonempty)
    (uv : ∀ p∈U, ExteriorCell V p) (vu : ∀ q∈V, ExteriorCell U q) : Disjoint (holeFill U) (holeFill V) := by
  apply Set.disjoint_left.mpr
  intro p pu pv
  obtain ⟨a,ha⟩ := non
  have emptyPath : EmptyReach ∅ p a := by
    have across := empty_line (S := ∅) (fun x => (x,p.2)) (by simp) (fun _ => .inl rfl) p.1 a.1
    have up := empty_line (S := ∅) (fun y => (a.1,y)) (by simp) (fun _ => .inr (.inr (.inl rfl))) p.2 a.2
    exact empty_trans across up
  obtain ⟨E,_,⟨w⟩⟩ := emptyPath
  have propagate {q : Cell} (path : Walk E p q) : ¬ExteriorCell U q ∧ ¬ExteriorCell V q := by
    induction path with
    | nil => exact ⟨pu,pv⟩
    | @snoc x y old e _ ih =>
      have freeU : x∉U := fun h => ih.2 (uv _ h)
      have freeV : x∉V := fun h => ih.1 (vu _ h)
      exact ⟨fun ext => ih.1 (exterior_of_reach (empty_edge freeU (exterior_free ext) e) ext),
        fun ext => ih.2 (exterior_of_reach (empty_edge freeV (exterior_free ext) e) ext)⟩
  exact (propagate w).2 (uv a ha)

/-- After filling all bounded holes on the original square grid, a connected
shape and its disjoint quarter-turn still have no cell in common. -/
theorem holeFill_quarter_disjoint (U : Finset Cell) (t : Cell) (non : U.Nonempty) (conn : Connected U)
    (apart : Disjoint U (U.image (quarter t))) : Disjoint (holeFill U) (holeFill (U.image (quarter t))) := by
  apply fills_disjoint_of_exterior non (fun p hp => (quarter_copies_exterior U t conn apart hp).2)
  intro q hq
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hq
  exact (quarter_copies_exterior U t conn apart ha).1

open Complex

/-! ## Periodic crossings and square-lattice packing -/

private def cartesian (z : ℂ) : Point := (z.re,z.im)

private theorem cartesian_injective : Function.Injective cartesian :=
  fun _ _ h => Complex.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

private def periodicTrace {a b : ℂ} (f : Path a b) (v : ℂ) : Set ℂ :=
  {z | ∃ m : ℤ, ∃ t, z = f t + (m:ℂ)*v}

private theorem trace_walk {p v : ℂ} (f : Path p (p+v)) (m : ℤ) (n : ℕ) :
    JoinedIn (periodicTrace f v) (p+(m:ℂ)*v) (p+((m:ℂ)+(n:ℂ))*v) := by
  have step (j : ℤ) : JoinedIn (periodicTrace f v) (p+(j:ℂ)*v) (p+((j:ℂ)+1)*v) := by
    have hj : JoinedIn (Set.range f) p (p+v) := ⟨f,Set.mem_range_self⟩
    have eq : p+((j:ℂ)+1)*v = p+v+(j:ℂ)*v := by ring
    rw [eq]
    apply (hj.map (f := fun z => z+(j:ℂ)*v) (by fun_prop)).mono
    rintro _ ⟨_,⟨t,rfl⟩,rfl⟩
    exact ⟨j,t,rfl⟩
  induction n with
  | zero =>
    simp only [Nat.cast_zero,add_zero]
    exact JoinedIn.refl ⟨m,0,by simp⟩
  | succ n ih =>
    have next := step (m+n)
    push_cast at next ⊢
    convert ih.trans next using 1
    ring

/-- Repeating two arbitrary paths by perpendicular periods forces an
intersection. Their starting positions and their shapes are unrestricted. -/
theorem periodic_paths_cross {A B : Set ℂ} {p q v : ℂ} (vne : v ≠ 0)
    (α : JoinedIn A p (p+v)) (β : JoinedIn B q (q+I*v)) :
    ∃ m n : ℤ, ∃ a ∈ A, ∃ b ∈ B, a+(m:ℂ)*v=b+(n:ℂ)*(I*v) := by
  obtain ⟨f,hf⟩ := α
  obtain ⟨g,hg⟩ := β
  let pos (z : ℂ) := cartesian (z/v)
  have cp : Continuous pos := by dsimp [pos,cartesian]; fun_prop
  have pinj : Function.Injective pos := fun a b e => (div_left_inj' vne).mp (cartesian_injective e)
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (f := fun t => (f t/v).im) (by fun_prop)
  obtain ⟨D,hD⟩ := isCompact_univ.exists_bound_of_continuousOn
    (f := fun t => (g t/v).re) (by fun_prop)
  let K := |C|+|D|+1
  have posK : 0<K := by dsimp [K]; positivity
  obtain ⟨N,large⟩ := exists_nat_gt (K+|(p/v).re|+|(q/v).im|)
  have hx (a : ℂ) (n : ℤ) : pos (a+(n:ℂ)*v) = ((a/v).re+n,(a/v).im) := by
    dsimp [pos,cartesian]; rw [add_div,mul_div_cancel_right₀ _ vne]; simp
  have hy (a : ℂ) (n : ℤ) : pos (a+(n:ℂ)*(I*v)) = ((a/v).re,(a/v).im+n) := by
    dsimp [pos,cartesian]; rw [add_div,← mul_assoc,mul_div_cancel_right₀ _ vne]; simp
  have fx := (trace_walk f (-(N:ℤ)) (N+N)).map cp.continuousOn
  have gy := (trace_walk g (-(N:ℤ)) (N+N)).map cp.continuousOn
  have nn : ((-(N:ℤ):ℤ):ℂ) + ((N+N:ℕ):ℂ) = ((N:ℤ):ℂ) := by push_cast; ring
  rw [nn,hx,hx] at fx; rw [nn,hy,hy] at gy
  have ab := strip_paths_meet posK fx gy (by
    rintro _ ⟨_,⟨m,t,rfl⟩,rfl⟩
    rw [hx]
    have b := hC t (Set.mem_univ t)
    rw [Real.norm_eq_abs] at b
    dsimp [K]; constructor <;> linarith [le_abs_self C,abs_nonneg D,
      le_abs_self (f t/v).im,neg_abs_le (f t/v).im]) (by
    rintro _ ⟨_,⟨n,t,rfl⟩,rfl⟩
    rw [hy]
    have b := hD t (Set.mem_univ t)
    rw [Real.norm_eq_abs] at b
    dsimp [K]; constructor <;> linarith [le_abs_self D,abs_nonneg C,
      le_abs_self (g t/v).re,neg_abs_le (g t/v).re])
    (by push_cast; linarith [le_abs_self (p/v).re,abs_nonneg (q/v).im])
    (by push_cast; linarith [neg_abs_le (p/v).re,abs_nonneg (q/v).im])
    (by push_cast; linarith [le_abs_self (q/v).im,abs_nonneg (p/v).re])
    (by push_cast; linarith [neg_abs_le (q/v).im,abs_nonneg (p/v).re])
  obtain ⟨_,⟨_,⟨m,t,rfl⟩,rfl⟩,⟨_,⟨n,s,rfl⟩,eq⟩⟩ := Set.not_disjoint_iff.mp ab
  exact ⟨m,n,f t,hf t,g s,hg s,(pinj eq).symm⟩

/-- Two short segments whose four cross distances are at least their length
bound cannot cross. The strict convexity of Euclidean distance handles ties. -/
private theorem short_segments_disjoint {a b c d : ℂ} {r : ℝ} (pos : 0<r)
    (ab : dist a b≤r) (cd : dist c d≤r) (ac : r≤dist a c) (ad : r≤dist a d)
    (bc : r≤dist b c) (bd : r≤dist b d) : Disjoint (segment ℝ a b) (segment ℝ c d) := by
  apply Set.disjoint_left.mpr
  intro z za zc
  have h₁ := dist_add_dist_of_mem_segment za
  have h₂ := dist_add_dist_of_mem_segment zc
  have t₁ := dist_triangle a z c
  have t₂ := dist_triangle a z d
  have t₃ := dist_triangle b z c
  have t₄ := dist_triangle b z d
  rw [dist_comm z b] at h₁
  rw [dist_comm c z] at h₂
  have a₁ : midpoint ℝ a c=z := (eq_midpoint_of_dist_eq_half (by linarith : dist a z=dist a c/2)
    (by linarith : dist z c=dist a c/2)).symm
  have a₂ : midpoint ℝ a d=z := (eq_midpoint_of_dist_eq_half (by linarith : dist a z=dist a d/2)
    (by linarith : dist z d=dist a d/2)).symm
  have e : c=d := (midpoint_eq_iff.mp a₁).symm.trans (midpoint_eq_iff.mp a₂)
  subst d
  simp only [segment_same,Set.mem_singleton_iff] at zc
  subst z
  simp only [dist_self] at *
  linarith

private def turnIndex (i : Cell) : Cell := (-i.2,i.1)
private abbrev east : Cell := (1,0)
def evenIndex (i : Cell) : Prop := (i.1+i.2)%2=0
instance (i : Cell) : Decidable (evenIndex i) := by unfold evenIndex; infer_instance

private theorem coord_add (i j : Cell) : coordinate (i+j)=coordinate i+coordinate j := by
  simp [coordinate]; ring

private theorem coord_neg (i : Cell) : coordinate (-i) = -coordinate i := by
  simp [coordinate]; ring

private theorem coord_zsmul (m : ℤ) (i : Cell) : coordinate (m • i)=(m:ℂ)*coordinate i := by
  simp [coordinate, zsmul_eq_mul]; ring

private theorem coord_turn (i : Cell) : coordinate (turnIndex i)=I*coordinate i := by
  apply Complex.ext <;> simp [coordinate,turnIndex,Complex.mul_re,Complex.mul_im]

private theorem coord_east : coordinate east = 1 := by simp [coordinate]

private theorem parity_shift (i t : Cell) (e : evenIndex t) : evenIndex (i+t) ↔ evenIndex i := by
  dsimp [evenIndex] at *; omega

private theorem parity_twice (v : Cell) (m : ℤ) : evenIndex ((2*m) • v) := by
  dsimp [evenIndex]; simp only [mul_assoc,← mul_add]
  omega

private theorem parity_neg (i : Cell) : evenIndex (-i) ↔ evenIndex i := by dsimp [evenIndex]; omega

private theorem parity_turn (i : Cell) : evenIndex (turnIndex i+east) ↔ ¬evenIndex i := by
  dsimp [evenIndex,turnIndex,east]; omega

/-- In coordinates centred at the half-turn centre the copy centres form
the integer square lattice. Odd sites carry the quarter-turned shape. -/
def packingCopy (K : Set ℂ) (i : Cell) : Set ℂ :=
  (fun x => coordinate i + (if evenIndex i then x else I*x)) '' K

private theorem copy_shift {K : Set ℂ} (i t : Cell) (even : evenIndex t) {z : ℂ}
    (hz : z∈packingCopy K i) : z+coordinate t∈packingCopy K (i+t) := by
  obtain ⟨x,hx,rfl⟩ := hz
  refine ⟨x,hx,?_⟩
  dsimp only
  rw [coord_add,if_congr (parity_shift i t even) rfl rfl]
  ring

private theorem copy_neg {K : Set ℂ} (sym : ∀ x∈K, -x∈K) (i : Cell) {z : ℂ}
    (hz : z∈packingCopy K i) : -z∈packingCopy K (-i) := by
  obtain ⟨x,hx,rfl⟩ := hz
  refine ⟨-x,sym _ hx,?_⟩
  dsimp only
  rw [coord_neg,if_congr (parity_neg i) rfl rfl]
  split_ifs <;> ring

private theorem copy_twist {K : Set ℂ} (sym : ∀ x∈K, -x∈K) (i : Cell) {z : ℂ}
    (hz : z∈packingCopy K i) : I*z+1∈packingCopy K (turnIndex i+east) := by
  obtain ⟨x,hx,rfl⟩ := hz
  by_cases e : evenIndex i
  · refine ⟨x,hx,?_⟩
    dsimp only
    rw [coord_add,coord_turn,coord_east,ite_eq_left e,ite_eq_right (fun h => (parity_turn i).mp h e)]
    ring
  · refine ⟨-x,sym _ hx,?_⟩
    dsimp only
    rw [coord_add,coord_turn,coord_east,ite_eq_right e,ite_eq_left ((parity_turn i).mpr e),mul_add,← mul_assoc I I x,I_mul_I]
    ring

private def shortLinks (C : Cell → Set ℂ) (r : ℝ) (J : Set Cell) : Set ℂ :=
  {z | ∃ i ∈ J, ∃ j ∈ J, ∃ a ∈ C i, ∃ b ∈ C j, dist a b≤r ∧ z∈segment ℝ a b}

private theorem links_of_disjoint_rows {C : Cell → Set ℂ} {r : ℝ} {J L : Set Cell} (pos : 0<r)
    (sep : ∀ i j, i≠j → ∀ a∈C i, ∀ b∈C j, r≤dist a b) (apart : Disjoint J L) :
    Disjoint (shortLinks C r J) (shortLinks C r L) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨i,hi,j,hj,a,ha,b,hb,d₁,z₁⟩ ⟨k,hk,l,hl,c,hc,d,hd,d₂,z₂⟩
  have ne {x y : Cell} (hx : x∈J) (hy : y∈L) : x≠y := fun e => Set.disjoint_left.mp apart (e ▸ hx) hy
  exact Set.disjoint_left.mp (short_segments_disjoint pos d₁ d₂ (sep _ _ (ne hi hk) _ ha _ hc)
    (sep _ _ (ne hi hl) _ ha _ hd) (sep _ _ (ne hj hk) _ hb _ hc) (sep _ _ (ne hj hl) _ hb _ hd)) z₁ z₂

private theorem in_shortLinks {C : Cell → Set ℂ} {r : ℝ} {J : Set Cell} (pos : 0≤r)
    {i : Cell} (hi : i∈J) : C i ⊆ shortLinks C r J := by
  intro z hz
  exact ⟨i,hi,i,hi,z,hz,z,hz,by simpa using pos,left_mem_segment ..⟩

private theorem map_shortLinks {C : Cell → Set ℂ} {r : ℝ} {J L : Set Cell}
    (k t : ℂ) (unit : ‖k‖=1) (g : Cell → Cell)
    (indices : ∀ i∈J, g i∈L) (copies : ∀ i, ∀ z∈C i, k*z+t∈C (g i))
    {z : ℂ} (hz : z∈shortLinks C r J) : k*z+t∈shortLinks C r L := by
  obtain ⟨i,hi,j,hj,a,ha,b,hb,d,h⟩ := hz
  refine ⟨_,indices i hi,_,indices j hj,_,copies i a ha,_,copies j b hb,?_,?_⟩
  · simpa only [dist_add_right,Complex.dist_eq,← mul_sub,norm_mul,unit,one_mul] using d
  · obtain ⟨u,v,hu,hv,uv,rfl⟩ := h
    refine ⟨u,v,hu,hv,uv,?_⟩
    simp only [Algebra.smul_def]
    rw [show u=1-v by linarith]
    push_cast
    ring

private def row (v base : Cell) : Set Cell := Set.range (fun m : ℤ => m • v + base)

private theorem transverse_rows {v : Cell} (far : 1<v.1^2+v.2^2) :
    Disjoint (row v 0) (row (turnIndex v) east) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨m,rfl⟩ ⟨n,e⟩
  have x := congrArg Prod.fst e
  have y := congrArg Prod.snd e
  simp [turnIndex,east,zsmul_eq_mul] at x y
  have a : m*v.1+n*v.2=1 := by linarith
  have b : m*v.2-n*v.1=0 := by linarith
  have eq : (m^2+n^2)*(v.1^2+v.2^2)=1 := by
    calc
      _ = (m*v.1+n*v.2)^2+(m*v.2-n*v.1)^2 := by ring
      _ = _ := by rw [a,b]; norm_num
  have pos : 0 < m^2+n^2 := by
    by_contra! h
    have h₀ : m^2+n^2=0 := by nlinarith [sq_nonneg m,sq_nonneg n]
    simp [h₀] at eq
  have e := mul_le_mul_of_nonneg_right (show 1≤ m^2+n^2 by omega) (show 0≤v.1^2+v.2^2 by omega)
  omega

private theorem links_translate {K : Set ℂ} {r : ℝ} (v base : Cell) (m : ℤ) {z : ℂ}
    (hz : z∈shortLinks (packingCopy K) r (row v base)) :
    z+((2*m:ℤ):ℂ)*coordinate v∈shortLinks (packingCopy K) r (row v base) := by
  let t := (2*m) • v
  have ct : coordinate t=((2*m:ℤ):ℂ)*coordinate v := coord_zsmul .. 
  rw [← ct]
  simpa using map_shortLinks 1 (coordinate t) (by simp) (fun i : Cell => i+t) (by
    rintro _ ⟨j,rfl⟩
    exact ⟨j+2*m,by simp [t,add_smul]; abel⟩)
    (fun i a ha => by simpa using copy_shift i t (parity_twice v m) ha) hz

private theorem copy_joined {K : Set ℂ} (conn : IsPathConnected K) (zero : 0∈K)
    (i : Cell) {z : ℂ} (hz : z∈packingCopy K i) : JoinedIn (packingCopy K i) (coordinate i) z := by
  obtain ⟨x,hx,rfl⟩ := hz
  have cp : Continuous (fun x : ℂ => coordinate i+if evenIndex i then x else I*x) := by
    split_ifs <;> fun_prop
  have h := (conn.joinedIn _ zero _ hx).map cp.continuousOn
  simpa [packingCopy] using h

/-- At a positive minimum separation between all copies, any pair attaining
it has nearest-neighbour centres. This also covers all simultaneous ties. -/
theorem closest_packing_copy {K : Set ℂ} (zero : 0∈K) (conn : IsPathConnected K)
    (sym : ∀ x∈K, -x∈K) {r : ℝ} (pos : 0<r)
    (sep : ∀ i j, i≠j → ∀ a∈packingCopy K i, ∀ b∈packingCopy K j, r≤dist a b)
    {v : Cell} {a b : ℂ} (ha : a∈packingCopy K 0) (hb : b∈packingCopy K v)
    (near : dist a b≤r) : v.1^2+v.2^2≤1 := by
  by_contra! far
  let line := shortLinks (packingCopy K) r (row v 0)
  let cross := shortLinks (packingCopy K) r (row (turnIndex v) east)
  have r₀ : (0:Cell)∈row v 0 := ⟨0,by simp⟩
  have rv : v∈row v 0 := ⟨1,by simp⟩
  have pa : JoinedIn line 0 a := by
    simpa [coordinate] using (copy_joined conn zero _ ha).mono (in_shortLinks pos.le r₀)
  have pb := (copy_joined conn zero _ hb).mono (in_shortLinks pos.le rv)
  have bridge : JoinedIn line a b := JoinedIn.of_segment_subset fun z hz => ⟨0,r₀,v,rv,a,ha,b,hb,near,hz⟩
  have first := (pa.trans bridge).trans pb.symm
  let w : ℂ := 2*coordinate v
  have ne : w≠0 := by
    have vne : v≠0 := by rintro rfl; norm_num at far
    have cn : coordinate v≠0 := fun e => vne (coordinate_injective (e.trans (by simp [coordinate])))
    exact mul_ne_zero (by norm_num) cn
  have reflMap (z : ℂ) (hz : z∈line) : -z+w∈line := by
    have e : coordinate ((2*(1:ℤ)) • v)=w := by rw [coord_zsmul]; norm_num [w]
    rw [← e]
    simpa using map_shortLinks (-1) (coordinate ((2*(1:ℤ)) • v)) (by simp)
      (fun i : Cell => -i+(2*(1:ℤ)) • v) (by
        rintro _ ⟨j,rfl⟩
        exact ⟨-j+2,by simp [add_smul]⟩)
      (fun i z hz => by simpa using copy_shift (-i) _ (parity_twice v 1) (copy_neg sym i hz)) hz
  have back := (first.map (f := fun z => -z+w) (by fun_prop)).mono (V := line) (Set.image_subset_iff.mpr (fun _ hz => reflMap _ hz))
  have p : JoinedIn line 0 (0+w) := by
    have eq : -coordinate v+w=coordinate v := by dsimp [w]; ring
    simpa [eq] using first.trans (by simpa only [eq,neg_zero,zero_add] using back.symm)
  have twistMap (z : ℂ) (hz : z∈line) : I*z+1∈cross := by
    apply map_shortLinks I 1 (by simp) (fun i => turnIndex i+east) _ (copy_twist sym) hz
    rintro _ ⟨j,rfl⟩
    exact ⟨j,by ext <;> simp [turnIndex,zsmul_eq_mul]⟩
  have q' := (p.map (f := fun z => I*z+1) (by fun_prop)).mono (V := cross) (Set.image_subset_iff.mpr (fun _ hz => twistMap _ hz))
  have q : JoinedIn cross 1 (1+I*w) := by simpa [add_comm] using q'
  obtain ⟨m,n,x,hx,y,hy,eq⟩ := periodic_paths_cross ne p q
  have x' := links_translate v 0 m hx
  have y' := links_translate (turnIndex v) east n hy
  have em : ((2*m:ℤ):ℂ)*coordinate v=(m:ℂ)*w := by dsimp [w]; push_cast; ring
  have en : ((2*n:ℤ):ℂ)*coordinate (turnIndex v)=(n:ℂ)*(I*w) := by rw [coord_turn]; dsimp [w]; push_cast; ring
  rw [em,eq] at x'; rw [en] at y'
  exact Set.disjoint_left.mp (links_of_disjoint_rows pos sep (transverse_rows far)) x' y'

private def place (i : Cell) (z : ℂ) := coordinate i + if evenIndex i then z else I*z

private theorem continuous_place : Continuous (fun w : Cell × ℂ => place w.1 w.2) := by
  apply continuous_prod_of_discrete_left.mpr
  intro i
  dsimp only [place]
  split_ifs <;> fun_prop

private theorem place_zero (i : Cell) : place i 0 = coordinate i := by simp [place]

private theorem base_copy (K : Set ℂ) : packingCopy K 0=K := by
  have e : evenIndex 0 := by decide
  simp [packingCopy,e,coordinate]

private theorem copy_mono {K L : Set ℂ} (h : K⊆L) (i : Cell) : packingCopy K i ⊆ packingCopy L i :=
  Set.image_mono h

private theorem even_neg {i : Cell} (e : evenIndex i) : evenIndex (-i) := (parity_neg i).mpr e

/-- Move a pair of sites to a pair whose first site is the origin. -/
private theorem reduce_copy_distances {K : Set ℂ} (sym : ∀ x∈K, -x∈K) {P : ℝ → Prop}
    (base : ∀ i : Cell, i≠0 → ∀ x∈K, ∀ y∈packingCopy K i, P (dist x y)) :
    ∀ i j : Cell, i≠j → ∀ x∈packingCopy K i, ∀ y∈packingCopy K j, P (dist x y) := by
  have ev {i j : Cell} (e : evenIndex i) (ne : i≠j) {x y : ℂ}
      (hx : x∈packingCopy K i) (hy : y∈packingCopy K j) : P (dist x y) := by
    have a := copy_shift i (-i) (even_neg e) hx
    have b := copy_shift j (-i) (even_neg e) hy
    simp only [add_neg_cancel,base_copy] at a
    have n : j + -i ≠ 0 := fun h => ne (sub_eq_zero.mp (by simpa [sub_eq_add_neg] using h)).symm
    simpa using base _ n _ a _ b
  intro i j ne x hx y hy
  by_cases e : evenIndex i
  · exact ev e ne hx hy
  have ij : turnIndex i+east ≠ turnIndex j+east := by
    intro h
    have he := add_right_cancel h
    exact ne (Prod.ext (congrArg Prod.snd he) (neg_injective (congrArg Prod.fst he)))
  have h := ev ((parity_turn i).mpr e) ij (copy_twist sym i hx) (copy_twist sym j hy)
  simpa only [dist_add_right,Complex.dist_eq,← mul_sub,norm_mul,norm_I,one_mul] using h

private abbrev PathParameter := Bool × unitInterval

private def signPoint (b : Bool) (z : ℂ) : ℂ := if b then z else -z

private theorem continuous_signPoint : Continuous (fun w : Bool × ℂ => signPoint w.1 w.2) := by
  apply continuous_prod_of_discrete_left.mpr
  intro b
  cases b <;> simp [signPoint] <;> fun_prop

private def prefixPoint (f : unitInterval → ℂ) (t : unitInterval) (u : PathParameter) : ℂ :=
  signPoint u.1 (f (min t u.2))

private theorem continuous_prefix {f : unitInterval → ℂ} (hf : Continuous f) :
    Continuous (fun w : unitInterval × PathParameter => prefixPoint f w.1 w.2) :=
  continuous_signPoint.comp (f := fun w : unitInterval × PathParameter => (w.2.1,f (min w.1 w.2.2))) (by fun_prop)

private def prefixSet (f : unitInterval → ℂ) (t : unitInterval) := Set.range (prefixPoint f t)

private theorem prefix_zero {f : unitInterval → ℂ} (start : f 0=0) (t : unitInterval) :
    0∈prefixSet f t := ⟨(true,0),by simp [prefixPoint,signPoint,start]⟩

private theorem prefix_sym (f : unitInterval → ℂ) (t : unitInterval) :
    ∀ x∈prefixSet f t, -x∈prefixSet f t := by
  rintro _ ⟨⟨b,s⟩,rfl⟩
  exact ⟨(!b,s),by cases b <;> simp [prefixPoint,signPoint]⟩

private theorem prefix_pathConnected {f : unitInterval → ℂ} (hf : Continuous f) (start : f 0=0)
    (t : unitInterval) : IsPathConnected (prefixSet f t) := by
  refine ⟨0,prefix_zero start t,?_⟩
  rintro _ ⟨⟨b,s⟩,rfl⟩
  let h (w : unitInterval) := prefixPoint f t (b,w)
  have hc : Continuous h := (continuous_prefix hf).comp (f := fun w : unitInterval => (t,(b,w))) (by fun_prop)
  let _ : PathConnectedSpace unitInterval := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Icc (0:ℝ) 1).isPathConnected ⟨0,by simp⟩)
  have j := (isPathConnected_range hc).joinedIn (h 0) (Set.mem_range_self _) (h s) (Set.mem_range_self _)
  have eq : h 0=0 := by cases b <;> simp [h,prefixPoint,signPoint,start]
  rw [eq] at j
  exact j.mono (by rintro _ ⟨w,rfl⟩; exact ⟨(b,w),rfl⟩)

@[simp] private theorem min_parameter_one (s : unitInterval) : min 1 s=s := min_eq_right s.property.2

private theorem prefix_full (f : unitInterval → ℂ) (t : unitInterval) : prefixSet f t ⊆ prefixSet f 1 := by
  rintro _ ⟨⟨b,s⟩,rfl⟩
  exact ⟨(b,min t s),by simp [prefixPoint]⟩

private def nearestSites : Finset Cell := {east,-east,(0,1),(0,-1)}

private theorem index_neighbors {v : Cell} (ne : v≠0) (sq : v.1^2+v.2^2≤1) : v∈nearestSites := by
  obtain ⟨j,k⟩ := v
  change j^2+k^2≤1 at sq
  have both (a b : ℤ) (h : a^2+b^2≤1) : -1≤a ∧ a≤1 := by
    constructor <;> by_contra! bad
    · have l : 0≤(-a-2)*(-a+2) := mul_nonneg (by omega) (by omega)
      nlinarith [sq_nonneg b]
    · have l : 0≤(a-2)*(a+2) := mul_nonneg (by omega) (by omega)
      nlinarith [sq_nonneg b]
  obtain ⟨jl,ju⟩ := both j k sq
  obtain ⟨kl,ku⟩ := both k j (by linarith)
  interval_cases j <;> interval_cases k <;> norm_num [nearestSites,east] at *

private theorem compact_positive_gap {A B : Set ℂ} (ka : IsCompact A) (kb : IsCompact B)
    (ha : A.Nonempty) (hb : B.Nonempty) (apart : Disjoint A B) :
    ∃ δ : ℝ, 0<δ ∧ ∀ a∈A, ∀ b∈B, δ≤dist a b := by
  obtain ⟨⟨x,y⟩,h,least⟩ := (ka.prod kb).exists_isMinOn (ha.prod hb) (f := fun z => dist z.1 z.2)
    (continuous_fst.dist continuous_snd).continuousOn
  refine ⟨dist x y,dist_pos.mpr (fun e => Set.disjoint_left.mp apart (e ▸ h.1) h.2),?_⟩
  intro a ha b hb
  exact (isMinOn_iff.mp least) (a,b) ⟨ha,hb⟩

private theorem index_norm_ge_one {i : Cell} (ne : i≠0) : 1≤‖coordinate i‖ := by
  have x := Complex.abs_re_le_norm (coordinate i)
  have y := Complex.abs_im_le_norm (coordinate i)
  simp [coordinate] at x y
  by_contra! h
  have hx : |(i.1:ℝ)|<1 := x.trans_lt h
  have hy : |(i.2:ℝ)|<1 := y.trans_lt h
  rw [abs_lt] at hx hy
  have a : (-1:ℤ) < i.1 ∧ i.1<1 := by exact_mod_cast hx
  have b : (-1:ℤ) < i.2 ∧ i.2<1 := by exact_mod_cast hy
  exact ne (Prod.ext (by dsimp; omega) (by dsimp; omega))

private theorem norm_place_sub (i : Cell) (y : ℂ) : ‖place i y-coordinate i‖=‖y‖ := by
  dsimp only [place]; split_ifs <;> simp

private theorem within_index_box {x y : ℂ} {i : Cell} {B : ℝ} {N : ℕ}
    (bx : ‖x‖≤B) (by' : ‖y‖≤B) (near : dist x (place i y)≤1) (large : 2*B+1≤N) :
    i∈Finset.Icc (-(N:ℤ),-(N:ℤ)) ((N:ℤ),(N:ℤ)) := by
  have l := dist_triangle (0:ℂ) x (place i y)
  have m := dist_triangle (0:ℂ) (place i y) (coordinate i)
  simp only [dist_zero_left] at l m
  rw [Complex.dist_eq,norm_place_sub] at m
  have hn : ‖coordinate i‖≤(N:ℝ) := by linarith
  have hx := (Complex.abs_re_le_norm (coordinate i)).trans hn
  have hy := (Complex.abs_im_le_norm (coordinate i)).trans hn
  simp only [coordinate,Complex.add_re,Complex.add_im,Complex.intCast_re,Complex.intCast_im,
    Complex.mul_I_re,Complex.mul_I_im,neg_zero,add_zero,zero_add] at hx hy
  have ix := abs_le.mp hx
  have iy := abs_le.mp hy
  rw [Finset.mem_Icc]
  exact ⟨⟨by exact_mod_cast ix.1,by exact_mod_cast iy.1⟩,⟨by exact_mod_cast ix.2,by exact_mod_cast iy.2⟩⟩

private theorem prefixes_pack (f : unitInterval → ℂ) (hf : Continuous f) (start : f 0=0)
    (nearest : ∀ i∈nearestSites, Disjoint (prefixSet f 1) (packingCopy (prefixSet f 1) i))
    (v : Cell) (vne : v≠0) : Disjoint (prefixSet f 1) (packingCopy (prefixSet f 1) v) := by
  classical
  let K := prefixSet f 1
  let T := ⋃ i∈nearestSites, packingCopy K i
  have kc : IsCompact K := isCompact_range ((continuous_prefix hf).comp (Continuous.prodMk_right 1))
  have tc : IsCompact T := nearestSites.isCompact_biUnion (fun i _ =>
    kc.image (continuous_place.comp (Continuous.prodMk_right i)))
  have kn : K.Nonempty := ⟨0,prefix_zero start 1⟩
  have tn : T.Nonempty := by
    refine ⟨place east 0,Set.mem_iUnion₂.mpr ⟨east,by simp [nearestSites],0,?_,rfl⟩⟩
    exact prefix_zero start 1
  have dis : Disjoint K T := Set.disjoint_iUnion_right.mpr (fun i =>
    Set.disjoint_iUnion_right.mpr (fun hi => nearest i hi))
  obtain ⟨δ,δpos,gap⟩ := compact_positive_gap kc tc kn tn dis
  let r := min 1 (δ/2)
  have rp : 0<r := lt_min zero_lt_one (by positivity)
  have rs : r≤1 := min_le_left .. 
  have rd : r<δ := (min_le_right ..).trans_lt (by linarith)
  obtain ⟨B,bound⟩ := kc.isBounded.exists_norm_le
  obtain ⟨N,large⟩ := exists_nat_ge (2*B+1)
  let sites := (Finset.Icc (-(N:ℤ),-(N:ℤ)) ((N:ℤ),(N:ℤ))).erase 0
  have localSite {i : Cell} (ne : i≠0) {x y : ℂ} (hx : x∈K) (hy : y∈K) (near : dist x (place i y)≤1) :
      i∈sites := Finset.mem_erase.mpr ⟨ne,within_index_box (bound _ hx) (bound _ hy) near large⟩
  apply Set.disjoint_left.mpr
  rintro x ⟨s,rsx⟩ ⟨y,⟨u,ruy⟩,ey⟩
  have hx : x∈K := ⟨s,rsx⟩
  have hy : y∈K := ⟨u,ruy⟩
  change place v y=x at ey
  have vin := localSite vne hx hy (by rw [ey]; simp)
  let _ : Nonempty (↑sites) := ⟨⟨v,vin⟩⟩
  let d (t : unitInterval) (p : (↑sites) × PathParameter × PathParameter) :=
    dist (prefixPoint f t p.2.1) (place p.1.val (prefixPoint f t p.2.2))
  have dc : Continuous (Function.uncurry d) := by
    let args₁ (w : unitInterval × ((↑sites) × PathParameter × PathParameter)) := (w.1,w.2.2.1)
    let args₂ (w : unitInterval × ((↑sites) × PathParameter × PathParameter)) := (w.1,w.2.2.2)
    have a : Continuous args₁ := by unfold args₁; fun_prop
    have b : Continuous args₂ := by unfold args₂; fun_prop
    exact ((continuous_prefix hf).comp a).dist (continuous_place.comp
      ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).prodMk ((continuous_prefix hf).comp b)))
  have initial (p : (↑sites) × PathParameter × PathParameter) : r≤d 0 p := by
    have z (s : PathParameter) : prefixPoint f 0 s=0 := by
      rcases s with ⟨b,t⟩; cases b <;> simp [prefixPoint,signPoint,start]
    dsimp only [d]
    rw [z,z,place_zero,dist_zero_left]
    exact rs.trans (index_norm_ge_one (Finset.mem_erase.mp p.1.property).1)
  have finish : ∃ p, d 1 p≤r := by
    refine ⟨(⟨v,vin⟩,s,u),?_⟩
    dsimp only [d]
    rw [rsx,ruy,ey,dist_self]
    exact rp.le
  obtain ⟨t,lower,p,attain⟩ := exists_contact_level d dc 0 1 r initial finish
  have sep₀ : ∀ i : Cell, i≠0 → ∀ x∈prefixSet f t, ∀ y∈packingCopy (prefixSet f t) i, r≤dist x y := by
    rintro i ne x ⟨s,rfl⟩ _ ⟨_,⟨u,rfl⟩,rfl⟩
    by_contra! close
    have h := localSite ne (prefix_full f t (Set.mem_range_self s)) (prefix_full f t (Set.mem_range_self u))
      (close.le.trans rs)
    exact (not_lt_of_ge (lower (⟨i,h⟩,s,u))) close
  let i := p.1.val
  have ha : prefixPoint f t p.2.1∈prefixSet f t := Set.mem_range_self _
  have hb : place i (prefixPoint f t p.2.2)∈packingCopy (prefixSet f t) i := ⟨_,Set.mem_range_self _,rfl⟩
  have sep := reduce_copy_distances (P := (r≤ ·)) (prefix_sym f t) sep₀
  have near := closest_packing_copy (prefix_zero start t) (prefix_pathConnected hf start t) (prefix_sym f t)
    rp sep ((base_copy _).symm ▸ ha) hb attain.le
  have hi := index_neighbors (Finset.mem_erase.mp p.1.property).1 near
  have g := gap _ (prefix_full f t ha) _ (Set.mem_iUnion₂.mpr ⟨i,hi,copy_mono (prefix_full f t) i hb⟩)
  change δ≤d t p at g
  linarith

/-- Any centrally symmetric path-connected set containing the origin packs at
all checkerboard sites once its four neighbouring quarter-turns are disjoint.
The set need not be bounded, open, or simply connected. -/
theorem lattice_packing_of_neighbors (U : Set ℂ) (zero : 0∈U) (conn : IsPathConnected U)
    (sym : ∀ x∈U, -x∈U) (near : ∀ i : Cell, i.1^2+i.2^2=1 → Disjoint U (packingCopy U i)) :
    Pairwise (fun i j : Cell => Disjoint (packingCopy U i) (packingCopy U j)) := by
  have fromBase (i : Cell) (ne : i≠0) : Disjoint U (packingCopy U i) := by
    apply Set.disjoint_left.mpr
    rintro a ha ⟨b,hb,eq⟩
    obtain ⟨g,hg⟩ := conn.joinedIn _ zero _ ha
    obtain ⟨h,hh⟩ := conn.joinedIn _ ha _ hb
    let f := g.trans h
    have rng : Set.range f = Set.range g ∪ Set.range h := Path.trans_range g h
    have inside : Set.range f ⊆ U := by
      rw [rng]
      exact Set.union_subset (by rintro _ ⟨t,rfl⟩; exact hg t) (by rintro _ ⟨t,rfl⟩; exact hh t)
    have sub : prefixSet f 1 ⊆ U := by
      rintro _ ⟨⟨e,t⟩,rfl⟩
      cases e
      · exact sym _ (inside (Set.mem_range_self _))
      · exact inside (Set.mem_range_self _)
    have full : Set.range f ⊆ prefixSet f 1 := by
      rintro _ ⟨t,rfl⟩
      exact ⟨(true,t),by simp [prefixPoint,signPoint]⟩
    have a' : a∈prefixSet f 1 := full (rng ▸ Set.mem_union_left _ ⟨1,g.target⟩)
    have b' : b∈prefixSet f 1 := full (rng ▸ Set.mem_union_right _ ⟨1,h.target⟩)
    have n (j : Cell) (hj : j∈nearestSites) : Disjoint (prefixSet f 1) (packingCopy (prefixSet f 1) j) := by
      apply (near j ?_).mono sub (copy_mono sub j)
      simp only [nearestSites,Finset.mem_insert,Finset.mem_singleton] at hj
      rcases hj with rfl|rfl|rfl|rfl <;> decide
    exact Set.disjoint_left.mp (prefixes_pack f f.continuous f.source n i ne) a' ⟨b,b',eq⟩
  have positive := reduce_copy_distances (P := (0< ·)) sym (fun i ne x hx y hy =>
    dist_pos.mpr (fun e => Set.disjoint_left.mp (fromBase i ne) (e ▸ hx) hy))
  intro i j ne
  exact Set.disjoint_left.mpr (fun z hz h => (dist_pos.mp (positive i j ne z hz z h)) rfl)

/-- The single quarter-turn z ↦ iz+1 already excludes the four nearest
neighbours by central symmetry and by applying the inverse quarter-turn. -/
theorem lattice_packing (U : Set ℂ) (zero : 0∈U) (conn : IsPathConnected U)
    (sym : ∀ x∈U, -x∈U) (free : ∀ x∈U, I*x+1∉U) :
    Pairwise (fun i j : Cell => Disjoint (packingCopy U i) (packingCopy U j)) := by
  apply lattice_packing_of_neighbors U zero conn sym
  intro j sq
  have ne : j≠0 := by rintro rfl; norm_num at sq
  have indices := index_neighbors ne sq.le
  simp only [nearestSites,Finset.mem_insert,Finset.mem_singleton] at indices
  have odd : ¬evenIndex j := by rcases indices with rfl|rfl|rfl|rfl <;> decide
  apply Set.disjoint_left.mpr
  rintro _ inside ⟨x,hx,rfl⟩
  dsimp only at inside
  rw [ite_eq_right odd] at inside
  rcases indices with rfl|rfl|rfl|rfl
  · rw [coord_east,add_comm] at inside
    exact free x hx inside
  · rw [coord_neg,coord_east] at inside
    apply free (-x) (sym _ hx)
    convert sym _ inside using 1
    ring
  · have e : coordinate (0,1)=I := by simp [coordinate]
    rw [e] at inside
    apply free (I+I*x) inside
    have v : I*(I+I*x)+1= -x := by rw [mul_add,← mul_assoc,I_mul_I]; ring
    rw [v]; exact sym _ hx
  · have e : coordinate (0,-1)= -I := by simp [coordinate]
    rw [e] at inside
    apply free (-(-I+I*x)) (sym _ inside)
    have v : I*(-(-I+I*x))+1=x := by rw [mul_neg,mul_add,mul_neg,← mul_assoc,I_mul_I]; ring
    rwa [v]


/-! ## The half-turn centre of a filled grid shape -/

def reflectCell (c p : Cell) : Cell := (2*c.1-p.1,2*c.2-p.2)

private theorem reflect_twice (c p : Cell) : reflectCell c (reflectCell c p)=p := by
  ext <;> dsimp [reflectCell] <;> omega

private theorem reflect_adj (c : Cell) (a b : Cell) (e : Adjacent a b) :
    Adjacent (reflectCell c a) (reflectCell c b) := by
  rcases e with rfl|rfl|rfl|rfl <;> simp [reflectCell,Adjacent] <;> omega

private theorem sub_adj_one (c : Cell) (a b : Cell) (e : Adjacent a b) : Adjacent (a-c) (b-c) := by
  rcases a with ⟨u,v⟩
  rcases c with ⟨s,t⟩
  rcases e with rfl|rfl|rfl|rfl <;> simp [Adjacent,Prod.mk_sub_mk] <;> omega

private theorem sub_adj_two (c : Cell) (a b : Cell) (e : Adjacent a b) : Adjacent (c-a) (c-b) := by
  rcases a with ⟨u,v⟩
  rcases c with ⟨s,t⟩
  rcases e with rfl|rfl|rfl|rfl <;> simp [Adjacent,Prod.mk_sub_mk] <;> omega

private theorem cw_adj (a b : Cell) (e : Adjacent a b) : Adjacent (cw a) (cw b) := by
  rcases e with rfl|rfl|rfl|rfl <;> simp [cw,Adjacent] <;> omega

private theorem cw_nonzero {x : Cell} (hx : x≠(0,0)) : cw x≠(0,0) := by
  rcases x with ⟨a,b⟩
  simpa [cw,and_comm] using hx

private theorem change_at_right {A : Finset Cell} {a b : Cell} (w : Walk A a b)
    (f : Cell → Cell) (leftward : ∀ x∈A, (f x).1<0) :
    change w f = sector (f b)-sector (f a) := by
  induction w with
  | nil => simp [change]
  | @snoc x y w _ hy ih =>
    have hx := leftward x w.end_mem
    have hy' := leftward y hy
    have e : slit (f x) (f y)=0 := by unfold slit; split_ifs <;> omega
    simp only [change,ih,inc,e]; omega

/-- A side-connected finite grid set invariant under a half-turn about a
lattice site separates that site from infinity, unless it already contains it. -/
theorem center_mem_holeFill (A : Finset Cell) (non : A.Nonempty) (conn : Connected A) (c : Cell)
    (sym : ∀ x∈A, reflectCell c x∈A) : c∈holeFill A := by
  intro ext
  obtain ⟨p,hp⟩ := non
  let T := A.image Prod.fst
  have nt : T.Nonempty := ⟨p.1,Finset.mem_image_of_mem _ hp⟩
  let e : Cell := (T.max' nt+1,0)
  have far (x : Cell) (hx : x∈A) : x.1<e.1 := by
    have h := T.le_max' _ (Finset.mem_image_of_mem _ hx); dsimp [e]; omega
  have ee : ExteriorCell A e := exterior_horizontal (fun h => lt_irrefl _ (far _ h)) 1 (.inl rfl)
    (fun x hx => by simpa using (far _ hx).le)
  obtain ⟨B,dis,⟨v⟩⟩ := exterior_connected ext ee
  obtain ⟨w⟩ := conn p hp _ (sym _ hp)
  have transport (f : Cell → Cell) (pres : ∀ x∈A, f x∈A)
      (edge : ∀ a b, Adjacent a b → Adjacent (f a) (f b)) :
      change w (fun x => f x-c) + change v (fun y => f (reflectCell c p)-y) =
      change v (fun y => f p-y) + (sector (f (reflectCell c p)-e)-sector (f p-e)) := by
    have grid := rectangle w v (fun x y => f x-y) (by
      intro a ha b hb ab x hx y hy xy
      have nz {k l : Cell} (hk : k∈A) (hl : l∈B) : f k-l≠(0,0) :=
        fun eq => Finset.disjoint_left.mp dis hl ((sub_eq_zero.mp eq) ▸ pres _ hk)
      apply inc_face _ _ _ _ (sub_adj_one _ _ _ (edge _ _ ab)) (sub_adj_two _ _ _ xy) _
        (nz ha hx) (nz hb hx) (nz ha hy) (nz hb hy)
      ext <;> dsimp <;> omega)
    rwa [change_at_right w (fun x => f x-e) (fun x hx => by have h := far _ (pres x hx); change (f x).1-e.1 < 0; omega)] at grid
  have first := transport id (fun _ h => h) (fun _ _ h => h)
  have second := transport (reflectCell c) sym (reflect_adj c)
  simp only [id_eq,reflect_twice] at first second
  have diff (x : Cell) : reflectCell c x-c = cw (cw (x-c)) := by
    ext <;> dsimp [reflectCell,cw] <;> omega
  have nz (x : Cell) (hx : x∈A) : x-c ≠ (0,0) :=
    fun e => exterior_free ext (sub_eq_zero.mp e ▸ hx)
  have hrot : change w (fun x => reflectCell c x-c) = change w (fun x => x-c) := by
    simp only [diff]
    rw [change_cw w (fun x => cw (x-c)) (fun a b h => cw_adj _ _ (sub_adj_one _ a b h))
      (fun x hx => cw_nonzero (nz x hx))]
    exact change_cw w _ (sub_adj_one c) nz
  rw [hrot] at second
  obtain ⟨k,par⟩ := change_mod w (fun x => x-c)
  rw [diff] at par
  have t₁ := sector_cw _ (nz p hp)
  have t₂ := sector_cw _ (cw_nonzero (nz p hp))
  omega

/-- The grid filling of a finite board is finite, including for an empty board. -/
theorem holeFill_finite (A : Finset Cell) : (holeFill A).Finite := by
  let T := (insert 0 A).image (boxRadius 0)
  have non : T.Nonempty := ⟨_,Finset.mem_image_of_mem _ (Finset.mem_insert_self ..)⟩
  let r := T.max' non
  have bound (q : Cell) (hq : q∈A) : boxRadius 0 q≤r :=
    T.le_max' _ (Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem hq))
  apply (Finset.Icc (-r,-r) (r,r)).finite_toSet.subset
  intro p hp
  have h : boxRadius 0 p≤r := by
    by_contra! gt
    exact hp (farthest_exterior A 0 p (fun h => (gt.not_ge (bound p h))) (fun q hq => (bound q hq).trans gt.le))
  have x := (le_max_left |2*p.1-(0:Cell).1| |2*p.2-(0:Cell).2|).trans h
  have y := (le_max_right |2*p.1-(0:Cell).1| |2*p.2-(0:Cell).2|).trans h
  simp only [Prod.fst_zero,Prod.snd_zero,sub_zero,abs_le] at x y
  exact Finset.mem_Icc.mpr ⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩⟩

noncomputable def filledCells (A : Finset Cell) : Finset Cell := (holeFill_finite A).toFinset

@[simp] theorem mem_filledCells (A : Finset Cell) (p : Cell) : p∈filledCells A ↔ ¬ExteriorCell A p :=
  Set.Finite.mem_toFinset ..

theorem subset_filledCells (A : Finset Cell) : A⊆filledCells A := fun p hp =>
  (mem_filledCells A p).mpr (fun ext => exterior_free ext hp)

/-- Every newly filled cell reaches an original cell, and filling preserves
edge-connectivity. -/
theorem filledCells_connected (A : Finset Cell) (conn : Connected A) : Connected (filledCells A) := by
  let F := filledCells A
  let T := (insert 0 F).image Prod.fst
  have non : T.Nonempty := ⟨_,Finset.mem_image_of_mem _ (Finset.mem_insert_self ..)⟩
  let M := T.max' non
  have bound (p : Cell) (hp : p∈F) : p.1≤M := T.le_max' _ (Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem hp))
  have walkToA (n : ℕ) : ∀ p∈F, M-p.1 < n → ∃ x∈A, Nonempty (Walk F p x) := by
    induction n with
    | zero => intro p hp lt; have := bound p hp; omega
    | succ n ih =>
      intro p hp h
      by_cases a : p∈A
      · exact ⟨p,a,⟨.nil hp⟩⟩
      let q : Cell := (p.1+1,p.2)
      have eq : Adjacent p q := .inl rfl
      have hq : q∈F := (mem_filledCells ..).mpr fun ext =>
        (mem_filledCells ..).mp hp (exterior_of_reach (empty_edge a (exterior_free ext) eq) ext)
      obtain ⟨x,hx,⟨w⟩⟩ := ih q hq (by dsimp [q]; omega)
      exact ⟨x,hx,⟨((Walk.nil hp).snoc eq hq).append w⟩⟩
  have reach (p : Cell) (hp : p∈F) := walkToA ((M-p.1).toNat+1) p hp (by omega)
  intro p hp q hq
  obtain ⟨a,ha,⟨w⟩⟩ := reach p hp
  obtain ⟨b,hb,⟨v⟩⟩ := reach q hq
  obtain ⟨u⟩ := conn a ha b hb
  exact ⟨(w.append (u.weaken (subset_filledCells A))).append v.reverse⟩

private theorem exterior_image {A : Finset Cell} (f : Cell ≃ Cell)
    (edges : ∀ a b, Adjacent a b → Adjacent (f a) (f b))
    {p : Cell} (ext : ExteriorCell A p) : ExteriorCell (A.image f) (f p) := by
  intro E
  obtain ⟨q,nq,B,dis,⟨w⟩⟩ := ext (E.image f.symm)
  refine ⟨f q,fun h => nq (Finset.mem_image.mpr ⟨f q,h,f.symm_apply_apply _⟩),B.image f,?_,⟨w.mapCells f edges⟩⟩
  apply Finset.disjoint_left.mpr
  intro z hz hy
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨b,hb,e⟩ := Finset.mem_image.mp hy
  exact Finset.disjoint_left.mp dis ha (f.injective e ▸ hb)

private theorem exterior_image_iff (A : Finset Cell) (f : Cell ≃ Cell)
    (edges : ∀ a b, Adjacent a b → Adjacent (f a) (f b))
    (inv : ∀ a b, Adjacent a b → Adjacent (f.symm a) (f.symm b)) (p : Cell) :
    ExteriorCell (A.image f) (f p) ↔ ExteriorCell A p := by
  constructor
  · intro h
    simpa [Finset.image_image,Function.comp_def] using exterior_image f.symm inv h
  · exact exterior_image f edges

private theorem filled_image (A : Finset Cell) (f : Cell ≃ Cell)
    (edges : ∀ a b, Adjacent a b → Adjacent (f a) (f b))
    (inv : ∀ a b, Adjacent a b → Adjacent (f.symm a) (f.symm b)) :
    (filledCells A).image f=filledCells (A.image f) := by
  ext q
  obtain ⟨p,rfl⟩ := f.surjective q
  simp [Finset.mem_image,exterior_image_iff A f edges inv]

private def quarterEquiv (t : Cell) : Cell ≃ Cell where
  toFun := quarter t
  invFun := unquarter t
  left_inv := unquarter_quarter t
  right_inv := quarter_unquarter t

private theorem inv_quarter_adj (t a b : Cell) (e : Adjacent a b) : Adjacent (unquarter t a) (unquarter t b) := by
  rcases e with rfl|rfl|rfl|rfl <;> simp [Adjacent,unquarter] <;> omega

private theorem fill_quarter (U : Finset Cell) (t : Cell) :
    (filledCells U).image (quarter t)=filledCells (U.image (quarter t)) :=
  filled_image U (quarterEquiv t) (quarter_adj t) (inv_quarter_adj t)

private def reflectEquiv (c : Cell) : Cell ≃ Cell where
  toFun := reflectCell c
  invFun := reflectCell c
  left_inv := reflect_twice c
  right_inv := reflect_twice c

private theorem fill_symmetric (U : Finset Cell) (c : Cell) (sym : ∀ x∈U, reflectCell c x∈U) :
    (filledCells U).image (reflectCell c)=filledCells U := by
  have same : U.image (reflectCell c)=U := by
    apply Finset.Subset.antisymm
    · intro z hz; obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz; exact sym p hp
    · intro p hp; exact Finset.mem_image.mpr ⟨_,sym p hp,reflect_twice c p⟩
  exact (filled_image U (reflectEquiv c) (reflect_adj c) (reflect_adj c)).trans (congrArg filledCells same)

open Complex

/-- The embedded graph of the cell centres and the unit edges between them. -/
def cellDrawing (U : Finset Cell) : Set ℂ :=
  {z | ∃ a∈U, ∃ b∈U, (a=b ∨ Adjacent a b) ∧ z∈segment ℝ (coordinate a) (coordinate b)}

private theorem drawing_center {U : Finset Cell} {p : Cell} (hp : p∈U) : coordinate p∈cellDrawing U :=
  ⟨p,hp,p,hp,.inl rfl,left_mem_segment ..⟩

private theorem cellDrawing_disjoint {A B : Finset Cell} (apart : Disjoint A B) :
    Disjoint (cellDrawing A) (cellDrawing B) := by
  have inside {U : Finset Cell} {z : ℂ} (h : z∈cellDrawing U) : cartesian z∈drawing U point := by
    obtain ⟨a,ha,b,hb,e,u,v,hu,hv,uv,rfl⟩ := h
    refine ⟨a,ha,b,hb,e,u,v,hu,hv,uv,?_⟩
    ext <;> simp [cartesian,coordinate,point,Complex.real_smul]
  exact Set.disjoint_left.mpr (fun _ ha hb => Set.disjoint_left.mp (drawing_disjoint apart) (inside ha) (inside hb))

private theorem cellDrawing_connected {U : Finset Cell} (non : U.Nonempty) (conn : Connected U) :
    IsPathConnected (cellDrawing U) := by
  obtain ⟨p,hp⟩ := non
  refine ⟨coordinate p,drawing_center hp,?_⟩
  rintro z ⟨a,ha,b,hb,e,hz⟩
  obtain ⟨w⟩ := conn p hp a ha
  have path {x y : Cell} (g : Walk U x y) : JoinedIn (cellDrawing U) (coordinate x) (coordinate y) := by
    induction g with
    | nil h => exact JoinedIn.refl (drawing_center h)
    | @snoc x y g xy hy ih =>
      exact ih.trans (JoinedIn.of_segment_subset (fun _ h => ⟨x,g.end_mem,y,hy,.inr xy,h⟩))
  apply (path w).trans (JoinedIn.of_segment_subset ?_)
  intro x hx
  exact ⟨a,ha,b,hb,e,(convex_segment ..).segment_subset (left_mem_segment ..) hz hx⟩

private theorem cellDrawing_rigid (A : Finset Cell) (f : Cell → Cell) (k t : ℂ)
    (edge : ∀ a b, Adjacent a b → Adjacent (f a) (f b))
    (values : ∀ p, coordinate (f p)=k*coordinate p+t) {z : ℂ} (hz : z∈cellDrawing A) :
    k*z+t∈cellDrawing (A.image f) := by
  obtain ⟨a,ha,b,hb,e,u,v,hu,hv,uv,rfl⟩ := hz
  refine ⟨f a,Finset.mem_image_of_mem _ ha,f b,Finset.mem_image_of_mem _ hb,e.imp (congrArg f) (edge a b),
    u,v,hu,hv,uv,?_⟩
  rw [values,values,show u=1-v by linarith]
  simp only [Algebra.smul_def]
  push_cast
  ring

private theorem coord_quarter (t a : Cell) : coordinate (quarter t a)=I*coordinate a+coordinate t := by
  apply Complex.ext <;> simp [coordinate,quarter,Complex.mul_re,Complex.mul_im] <;> ring

private theorem coord_reflect (c p : Cell) : coordinate (reflectCell c p)= -1*coordinate p+2*coordinate c := by
  simp [coordinate,reflectCell]; ring

/-- Send the half-turn centre to zero and its quarter-turned image to one. -/
noncomputable def gridPackingChart (c t : Cell) (z : ℂ) : ℂ :=
  (z-coordinate c)/(coordinate (quarter t c)-coordinate c)

/-- Packing for a finite grid shape with a lattice-site half-turn centre.
The packed set contains the embedded graph of its entire hole filling. -/
theorem filled_grid_packing (A : Finset Cell) (non : A.Nonempty) (conn : Connected A)
    (c t : Cell) (sym : ∀ x∈A, reflectCell c x∈A) (apart : Disjoint A (A.image (quarter t))) :
    Pairwise (fun i j : Cell => Disjoint (packingCopy (gridPackingChart c t '' cellDrawing (filledCells A)) i)
      (packingCopy (gridPackingChart c t '' cellDrawing (filledCells A)) j)) := by
  let F := filledCells A
  have centre : c∈F := (mem_filledCells A c).mpr (center_mem_holeFill A non conn c sym)
  have free : Disjoint F (F.image (quarter t)) := by
    rw [show F.image (quarter t)=filledCells (A.image (quarter t)) from fill_quarter A t]
    exact Finset.disjoint_left.mpr (fun z hz hq =>
      Set.disjoint_left.mp (holeFill_quarter_disjoint A t non conn apart) ((mem_filledCells A z).mp hz)
        ((mem_filledCells ..).mp hq))
  let d := coordinate (quarter t c)-coordinate c
  have dne : d≠0 := by
    intro e
    have eq := coordinate_injective (sub_eq_zero.mp e)
    exact Finset.disjoint_left.mp free centre (Finset.mem_image.mpr ⟨_,centre,eq⟩)
  let f := gridPackingChart c t
  have finj : Function.Injective f := fun _ _ h => sub_left_injective ((div_left_inj' dne).mp h)
  have shift (z : ℂ) : f (I*z+coordinate t)=I*f z+1 := by
    change (I*z+coordinate t-coordinate c)/d=I*((z-coordinate c)/d)+1
    field_simp [dne]
    dsimp [d]; rw [coord_quarter]; ring
  apply lattice_packing
  · exact ⟨coordinate c,drawing_center centre,by simp [gridPackingChart]⟩
  · exact (cellDrawing_connected ⟨_,centre⟩ (filledCells_connected A conn)).image
      (show Continuous (gridPackingChart c t) by unfold gridPackingChart; fun_prop)
  · rintro _ ⟨z,hz,rfl⟩
    have h := cellDrawing_rigid F (reflectCell c) (-1) (2*coordinate c) (reflect_adj c) (coord_reflect c) hz
    rw [show F.image (reflectCell c)=F from fill_symmetric A c sym] at h
    refine ⟨_,h,?_⟩
    unfold gridPackingChart; ring
  · rintro _ ⟨z,hz,rfl⟩ ⟨w,hw,eq⟩
    have h := cellDrawing_rigid F (quarter t) I (coordinate t) (quarter_adj t) (coord_quarter t) hz
    have same : w=I*z+coordinate t := finj (eq.trans (shift z).symm)
    exact Set.disjoint_left.mp (cellDrawing_disjoint free) (same ▸ hw) h

/-- A pixel of the doubled graph is the sum of the labels of either a
repeated vertex or the endpoints of one unit edge. -/
private theorem double_membership (A : Finset Cell) (z : Cell) :
    z∈doubledBoard A ↔ ∃ p∈A, ∃ q∈A, (p=q ∨ Adjacent p q) ∧ z=p+q := by
  constructor
  · obtain ⟨k,p,rfl⟩ := is_pixel z
    rw [mem_doubledBoard]
    cases k with
    | vertex =>
      intro hp; exact ⟨p,hp,p,hp,.inl rfl,by ext <;> dsimp [gridPoint] <;> omega⟩
    | horizontal =>
      rintro ⟨hp,hq⟩
      exact ⟨p,hp,_,hq,.inr (direction_adj .east p),by ext <;> dsimp [gridPoint,Direction.step] <;> omega⟩
    | vertical =>
      rintro ⟨hp,hq⟩
      exact ⟨p,hp,_,hq,.inr (direction_adj .north p),by ext <;> dsimp [gridPoint,Direction.step] <;> omega⟩
    | face => exact False.elim
  · rintro ⟨p,hp,q,hq,e,rfl⟩
    rcases e with rfl|pq
    · have eq : p+p=gridPoint .vertex p := by ext <;> dsimp [gridPoint] <;> omega
      exact eq ▸ (mem_doubledBoard A .vertex p).mpr hp
    · obtain ⟨d,rfl⟩ := unit_direction pq
      have eq : p+d.step p=d.step (gridPoint .vertex p) := by
        cases d <;> ext <;> dsimp [Direction.step,gridPoint] <;> omega
      exact eq ▸ (mid_mem A d p).mpr ⟨hp,hq⟩

private theorem doubled_connected (A : Finset Cell) (conn : Connected A) : Connected (doubledBoard A) := by
  have toNative (z : Cell) (hz : z∈doubledBoard A) :
      ∃ p∈A, Nonempty (Walk (doubledBoard A) (gridPoint .vertex p) z) := by
    obtain ⟨p,hp,q,_,e,rfl⟩ := (double_membership A z).mp hz
    have walk := Walk.nil ((mem_doubledBoard A .vertex p).mpr hp)
    refine ⟨p,hp,?_⟩
    rcases e with rfl|pq
    · have eq : p+p=gridPoint .vertex p := by ext <;> dsimp [gridPoint] <;> omega
      exact ⟨eq ▸ walk⟩
    · obtain ⟨d,rfl⟩ := unit_direction pq
      have eq : p+d.step p=d.step (gridPoint .vertex p) := by
        cases d <;> ext <;> dsimp [Direction.step,gridPoint] <;> omega
      exact ⟨walk.snoc (eq ▸ direction_adj d _) hz⟩
  intro x hx y hy
  obtain ⟨p,hp,⟨a⟩⟩ := toNative x hx
  obtain ⟨q,hq,⟨b⟩⟩ := toNative y hy
  obtain ⟨v⟩ := conn p hp q hq
  obtain ⟨u⟩ := double_path v
  exact ⟨(a.reverse.append u).append b⟩

private theorem doubled_disjoint {A B : Finset Cell} (dis : Disjoint A B) :
    Disjoint (doubledBoard A) (doubledBoard B) := by
  apply Finset.disjoint_left.mpr
  intro z ha hb
  obtain ⟨k,p,rfl⟩ := is_pixel z
  rw [mem_doubledBoard] at ha hb
  cases k with
  | vertex => exact Finset.disjoint_left.mp dis ha hb
  | horizontal => exact Finset.disjoint_left.mp dis ha.1 hb.1
  | vertical => exact Finset.disjoint_left.mp dis ha.1 hb.1
  | face => exact ha

/-- The connected, centred drawing which contains all original vertices
and edges on a doubled grid, in the packing coordinates. The half-turn
of the original grid is p ↦ k−p, including half-integral centres. -/
noncomputable def packedGrid (A : Finset Cell) (k t : Cell) : Set ℂ :=
  gridPackingChart k (t+t) '' cellDrawing (filledCells (doubledBoard A))

/-- All copies of the protected grid drawing pack under a single
quarter-turn avoidance assumption, for every relative orientation of the two
rotation centres and the original square lattice. -/
theorem grid_packing (A : Finset Cell) (non : A.Nonempty) (conn : Connected A)
    (k t : Cell) (sym : ∀ p∈A, k-p∈A) (free : Disjoint A (A.image (quarter t))) :
    Pairwise (fun i j : Cell => Disjoint (packingCopy (packedGrid A k t) i)
      (packingCopy (packedGrid A k t) j)) := by
  have adj (p q : Cell) (h : Adjacent p q) : Adjacent (k-p) (k-q) := sub_adj_two k p q h
  have sym₂ (z : Cell) (hz : z∈doubledBoard A) : reflectCell k z∈doubledBoard A := by
    obtain ⟨p,hp,q,hq,e,rfl⟩ := (double_membership A z).mp hz
    exact (double_membership ..).mpr ⟨_,sym p hp,_,sym q hq,e.imp (congrArg (fun p => k-p)) (adj p q),
      by ext <;> dsimp [reflectCell] <;> omega⟩
  have inc : (doubledBoard A).image (quarter (t+t)) ⊆ doubledBoard (A.image (quarter t)) := by
    intro z hz
    obtain ⟨_,h,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨p,hp,q,hq,e,rfl⟩ := (double_membership ..).mp h
    exact (double_membership ..).mpr ⟨_,Finset.mem_image_of_mem _ hp,_,Finset.mem_image_of_mem _ hq,
      e.imp (congrArg _) (quarter_adj t p q),by ext <;> dsimp [quarter] <;> omega⟩
  obtain ⟨p,hp⟩ := non
  exact filled_grid_packing (doubledBoard A) ⟨_,(mem_doubledBoard A .vertex p).mpr hp⟩
    (doubled_connected A conn) k (t+t) sym₂ ((doubled_disjoint free).mono_right inc)

/-- Two genuinely different dissections force a packed protected drawing
containing every right and bottom support cell of the original board. -/
theorem distinct_splits_force_packing {S : Finset Cell} (u v : Split S) (different : ¬SamePartition u v) :
    ∃ m M L U, Support u v m M ∧ OutsideComponent u v m M L ∧ ProtectedRegion u v L U ∧
      (∀ p∈S, (axisX u.shift v.shift p=M ∨ axisY u.shift v.shift p=m) →
        p∈U ∧ paired u.shift v.shift p∈U) ∧
      Pairwise (fun i j : Cell => Disjoint (packingCopy (packedGrid U (paired u.shift v.shift 0) u.shift) i)
        (packingCopy (packedGrid U (paired u.shift v.shift 0) u.shift) j)) := by
  obtain ⟨m,M,L,U,supp,outside,hU,sides⟩ := distinct_splits_force_protected_region u v different
  refine ⟨m,M,L,U,supp,outside,hU,sides,grid_packing U hU.nonempty hU.connected _ _ ?_ hU.free⟩
  intro p hp
  have eq : paired u.shift v.shift 0-p=paired u.shift v.shift p := by ext <;> dsimp [paired,quarter] <;> omega
  rw [eq,← hU.invariant]
  exact Finset.mem_image_of_mem _ hp


variable {T : Finset Cell}

/-! ## The extremal obstruction for a refinement -/

/-- The two images of any common first-piece cell differ by the full
separation of the rotations in the support coordinates. -/
theorem support_width_ge_separation (u v : Split S) (different : ¬SamePartition u v)
    {m M : ℤ} (supp : Support u v m M) : separation u.shift v.shift ≤ M-m := by
  obtain ⟨p,hp⟩ := (four_intersections u v different).1
  obtain ⟨hu,hv⟩ := Finset.mem_inter.mp hp
  have lo := (supp.bounds _ (u.of_second (u.quarter_mem hu))).1
  have hi := (supp.bounds _ (v.of_second (v.quarter_mem hv))).2.1
  rw [axisX_quarter_left] at lo
  rw [axisX_quarter_right] at hi
  omega

/-- A map back to the original cells. Only the two colours, adjacency of
occupied cells, and the half-turn on the common core are used here. -/
structure RefinementMap (u v : Split S) (u' v' : Split T) where
  parent : Cell → Cell
  onto : ∀ p∈S, ∃ x∈T, parent x=p
  board : ∀ x∈T, parent x∈S
  first : ∀ x∈T, x∈u'.first ↔ parent x∈u.first
  otherFirst : ∀ x∈T, x∈v'.first ↔ parent x∈v.first
  step : ∀ x∈T, ∀ y∈T, Adjacent x y → parent x=parent y ∨ Adjacent (parent x) (parent y)
  halfTurn : ∀ x∈core u' v', parent (paired u'.shift v'.shift x)=paired u.shift v.shift (parent x)

namespace RefinementMap
variable {u v : Split S} {u' v' : Split T} (f : RefinementMap u v u' v')

theorem otherSecond {x : Cell} (hx : x∈T) : x∈v'.second ↔ f.parent x∈v.second := by
  rw [v'.second_iff,v.second_iff,f.otherFirst x hx]
  simp [hx,f.board x hx]

theorem mixed {x : Cell} (hx : x∈u'.first ∩ v'.second) : f.parent x∈u.first ∩ v.second := by
  obtain ⟨ha,hb⟩ := Finset.mem_inter.mp hx
  have h := u'.of_first ha
  exact Finset.mem_inter.mpr ⟨(f.first x h).mp ha,(f.otherSecond h).mp hb⟩

theorem core_mem {x : Cell} (hx : x∈core u' v') : f.parent x∈core u v := by
  obtain ⟨a,b⟩ := (mem_core u' v' x).mp hx
  have p := Finset.mem_inter.mp (f.mixed (Finset.mem_inter.mpr a))
  have q := Finset.mem_inter.mp (f.mixed (Finset.mem_inter.mpr b))
  rw [f.halfTurn x hx] at q
  exact (mem_core u v _).mpr ⟨p,q⟩

include f in
theorem different (h : ¬SamePartition u v) : ¬SamePartition u' v' := by
  have eqFirst {p : Cell} (hp : p∈S) (k : u'.first=v'.first) : p∈u.first ↔ p∈v.first := by
    obtain ⟨x,hx,rfl⟩ := f.onto p hp
    rw [← f.first x hx,← f.otherFirst x hx,k]
  have eqOther {p : Cell} (hp : p∈S) (k : u'.first=v'.second) : p∈u.first ↔ p∈v.second := by
    obtain ⟨x,hx,rfl⟩ := f.onto p hp
    rw [← f.first x hx,← f.otherSecond hx,k]
  rintro (⟨a,_⟩|⟨a,_⟩)
  · exact h (same_of_first_in u v (fun p hp => (eqFirst (u.of_first hp) a).mp hp))
  · exact h (swapped_of_first_in u v (fun p hp => (eqOther (u.of_first hp) a).mp hp))

private theorem same_component {L : Finset Cell} (component : ComponentOf (u.first ∩ v.second) L)
    {a b : Cell} (w : Walk (u'.first ∩ v'.second) a b) (ha : f.parent a∈L) : f.parent b∈L := by
  induction w with
  | nil => exact ha
  | @snoc x y w xy hy ih =>
    rcases f.step x (u'.of_first (Finset.mem_inter.mp w.end_mem).1) y (u'.of_first (Finset.mem_inter.mp hy).1) xy with e|e
    · exact e ▸ ih
    · exact component.closed _ ih _ (f.mixed hy) e

/-- One surviving outside cell identifies the original component of every
right or bottom extremum, no matter how a refinement moves the other cells. -/
theorem extreme_parent (different : ¬SamePartition u v) {L : Finset Cell}
    (comp : ComponentOf (u.first ∩ v.second) L)
    (witness : ∃ p∈u'.first ∩ v'.second, f.parent p∈L ∧ ∃ q, Adjacent p q ∧ ExteriorCell T q)
    {m M : ℤ} (supp : Support u' v' m M) {p : Cell} (hp : p∈T)
    (side : axisX u'.shift v'.shift p=M ∨ axisY u'.shift v'.shift p=m) :
    f.parent p∈core u v ∩ L := by
  have diff := f.different different
  have ne : u'.shift≠v'.shift := fun eq => diff (.inl (uniqueness_same_center u' v' (congrArg twiceCenter eq)))
  obtain ⟨L',o⟩ := outsideComponent_exists u' v' diff ne supp
  obtain ⟨a,ha,old,ex⟩ := witness
  have seed := o.2 a ha (.inr (.inr (.inr (.inr ex))))
  have k := (support_sides u' v' ne supp hp).1 side
  have line := o.2 p (Finset.mem_inter.mpr ((mem_core u' v' p).mp k).1)
    (side.elim (fun x => .inr (.inl x)) (fun y => .inr (.inr (.inl y))))
  obtain ⟨w⟩ := o.1.connected a seed p line
  exact Finset.mem_inter.mpr ⟨f.core_mem k,f.same_component comp (w.weaken o.1.subset) old⟩

/-- An occupied cell cannot be moved right of *all* cells lying over the
original outside common core if the two original partitions differ. -/
theorem no_escape {L : Finset Cell} (diff : ¬SamePartition u v)
    (comp : ComponentOf (u.first ∩ v.second) L)
    (seen : ∃ p∈u'.first ∩ v'.second, f.parent p∈L ∧ ∃ q, Adjacent p q ∧ ExteriorCell T q)
    (p : Cell) (hp : p∈T) : ∃ q∈T, f.parent q∈core u v ∩ L ∧
      axisX u'.shift v'.shift p ≤ axisX u'.shift v'.shift q := by
  have ne : u'.shift≠v'.shift := fun eq => f.different diff (.inl (uniqueness_same_center u' v' (congrArg twiceCenter eq)))
  obtain ⟨m,M,s⟩ := support_exists u' v' ne
  obtain ⟨q,hq,e⟩ := s.right
  exact ⟨q,hq,f.extreme_parent diff comp seen s hq (.inl e),e ▸ (s.bounds p hp).2.1⟩

/-- Compressing all possible extreme cells into a region whose right edge
minus its bottom coordinate is less than the rotation separation is impossible. -/
theorem no_compression {L : Finset Cell} (diff : ¬SamePartition u v)
    (comp : ComponentOf (u.first ∩ v.second) L)
    (seen : ∃ p∈u'.first ∩ v'.second, f.parent p∈L ∧ ∃ q, Adjacent p q ∧ ExteriorCell T q)
    (b a : ℤ) (small : b-a<separation u'.shift v'.shift)
    (fixed : ∀ p∈T, f.parent p∈core u v ∩ L → axisX u'.shift v'.shift p≤b ∧ a≤axisY u'.shift v'.shift p) : False := by
  have diff' := f.different diff
  have ne : u'.shift≠v'.shift := fun eq => diff' (.inl (uniqueness_same_center u' v' (congrArg twiceCenter eq)))
  obtain ⟨m,M,s⟩ := support_exists u' v' ne
  obtain ⟨x,hx,rx⟩ := s.right
  obtain ⟨y,hy,by'⟩ := s.bottom
  have xb := (fixed x hx (f.extreme_parent diff comp seen s hx (.inl rx))).1
  have ya := (fixed y hy (f.extreme_parent diff comp seen s hy (.inr by'))).2
  have wide := support_width_ge_separation u' v' diff' s
  omega

/-- Composing replacements keeps the original parent of each occupied cell. -/
def comp {W : Finset Cell} {s t : Split W} (g : RefinementMap u' v' s t) : RefinementMap u v s t where
  parent := f.parent ∘ g.parent
  onto p hp := by
    obtain ⟨x,hx,e⟩ := f.onto p hp
    obtain ⟨y,hy,ey⟩ := g.onto x hx
    exact ⟨y,hy,by simp [ey,e]⟩
  board _ hp := f.board _ (g.board _ hp)
  first _ hp := (g.first _ hp).trans (f.first _ (g.board _ hp))
  otherFirst _ hp := (g.otherFirst _ hp).trans (f.otherFirst _ (g.board _ hp))
  step x hx y hy xy := (g.step x hx y hy xy).elim (fun e => .inl (congrArg f.parent e))
    (f.step _ (g.board _ hx) _ (g.board _ hy))
  halfTurn x hx := by
    simp only [Function.comp_apply,g.halfTurn x hx,f.halfTurn _ (g.core_mem hx)]

end RefinementMap

/-- Each parent is represented by a finite, connected set of cells. Distinct
parents have disjoint sets. Adjacency can occur only between original neighbours. -/
structure CellReplacement where
  fiber : Cell → Finset Cell
  nonempty : ∀ p, (fiber p).Nonempty
  connected : ∀ p, Connected (fiber p)
  disjoint : Pairwise (fun p q : Cell => Disjoint (fiber p) (fiber q))
  adjacent : ∀ p q x, x∈fiber p → ∀ y∈fiber q, Adjacent x y → p=q ∨ Adjacent p q

namespace CellReplacement
variable (f : CellReplacement)

def expand (A : Finset Cell) := A.biUnion f.fiber

theorem mem_expand (A : Finset Cell) (x : Cell) : x∈f.expand A ↔ ∃ p∈A, x∈f.fiber p := Finset.mem_biUnion

theorem fiber_sub {A : Finset Cell} {p : Cell} (hp : p∈A) : f.fiber p⊆f.expand A :=
  fun _ hx => (f.mem_expand ..).mpr ⟨p,hp,hx⟩

noncomputable def parent (f : CellReplacement) (x : Cell) : Cell := by
  classical
  exact if h : ∃ p, x∈f.fiber p then Classical.choose h else 0

theorem parent_of {p x : Cell} (hx : x∈f.fiber p) : f.parent x=p := by
  have h : ∃ p, x∈f.fiber p := ⟨p,hx⟩
  simp only [parent,dite_eq_left h]
  by_contra ne
  exact Finset.disjoint_left.mp (f.disjoint ne) (Classical.choose_spec h) hx

theorem fiber_of {A : Finset Cell} {x : Cell} (hx : x∈f.expand A) : f.parent x∈A ∧ x∈f.fiber (f.parent x) := by
  obtain ⟨p,hp,fx⟩ := (f.mem_expand ..).mp hx
  rw [f.parent_of fx]
  exact ⟨hp,fx⟩

theorem lift_walk (A : Finset Cell)
    (contact : ∀ p∈A, ∀ q∈A, Adjacent p q → ∃ x∈f.fiber p, ∃ y∈f.fiber q, Adjacent x y)
    {p q : Cell} (w : Walk A p q) :
    ∀ x∈f.fiber p, ∀ y∈f.fiber q, Nonempty (Walk (f.expand A) x y) := by
  induction w with
  | nil hp =>
    intro x hx y hy
    exact ((f.connected _ ) _ hx _ hy).map (·.weaken (f.fiber_sub hp))
  | @snoc q r w edge hr ih =>
    intro x hx y hy
    obtain ⟨a,ha,b,hb,ab⟩ := contact q w.end_mem r hr edge
    obtain ⟨u⟩ := ih x hx a ha
    obtain ⟨v⟩ := f.connected r b hb y hy
    exact ⟨(u.snoc ab (f.fiber_sub hr hb)).append (v.weaken (f.fiber_sub hr))⟩

theorem expand_connected (A : Finset Cell) (conn : Connected A)
    (contact : ∀ p∈A, ∀ q∈A, Adjacent p q → ∃ x∈f.fiber p, ∃ y∈f.fiber q, Adjacent x y) :
    Connected (f.expand A) := by
  intro x hx y hy
  obtain ⟨p,hp,fx⟩ := (f.mem_expand ..).mp hx
  obtain ⟨q,hq,fy⟩ := (f.mem_expand ..).mp hy
  obtain ⟨w⟩ := conn p hp q hq
  exact f.lift_walk A contact w x fx y fy

/-- A replacement with contacts across every original edge also lifts empty
paths to infinity. This preserves a chosen outside witness through a sequence
of deformations. -/
theorem exterior_fiber (contact : ∀ p q, Adjacent p q → ∃ x∈f.fiber p, ∃ y∈f.fiber q, Adjacent x y)
    {p x : Cell} (outside : ExteriorCell S p) (hx : x∈f.fiber p) : ExteriorCell (f.expand S) x := by
  intro E
  obtain ⟨q,nq,B,dis,⟨w⟩⟩ := outside (E.image f.parent)
  obtain ⟨y,hy⟩ := f.nonempty q
  refine ⟨y,fun h => nq (Finset.mem_image.mpr ⟨y,h,f.parent_of hy⟩),f.expand B,?_,
    f.lift_walk B (fun a _ b _ => contact a b) w x hx y hy⟩
  exact Finset.disjoint_left.mpr (fun _ a b => Finset.disjoint_left.mp dis (f.fiber_of a).1 (f.fiber_of b).1)

theorem exposed_fiber (contact : ∀ p q, Adjacent p q → ∃ x∈f.fiber p, ∃ y∈f.fiber q, Adjacent x y)
    {p : Cell} (outside : ∃ q, Adjacent p q ∧ ExteriorCell S q) :
    ∃ x∈f.fiber p, ∃ y, Adjacent x y ∧ ExteriorCell (f.expand S) y := by
  obtain ⟨q,adj,ext⟩ := outside
  obtain ⟨x,hx,y,hy,edge⟩ := contact p q adj
  exact ⟨x,hx,y,edge,f.exterior_fiber contact ext hy⟩

def RespectsRotation {S : Finset Cell} (s : Split S) (t : Cell) : Prop :=
  ∀ p∈s.first, (f.fiber p).image (quarter t)=f.fiber (quarter s.shift p)

theorem expand_rotated (s : Split S) (t : Cell) (rot : f.RespectsRotation s t) :
    (f.expand s.first).image (quarter t)=f.expand s.second := by
  ext y
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨p,hp,fx⟩ := (f.mem_expand ..).mp hx
    exact (f.mem_expand ..).mpr ⟨_,s.quarter_mem hp,rot p hp ▸ Finset.mem_image_of_mem _ fx⟩
  · intro h
    obtain ⟨q,hq,fy⟩ := (f.mem_expand ..).mp h
    obtain ⟨p,hp,rfl⟩ := s.mem_second.mp hq
    rw [← rot p hp] at fy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp fy
    exact Finset.mem_image_of_mem _ (f.fiber_sub hp hx)

/-- Replace both pieces using the same cells. The incident pairs needed
for connectivity may be chosen separately for the two original splits. -/
def split (s : Split S) (t : Cell) (rot : f.RespectsRotation s t)
    (conn : Connected (f.expand s.first)) : Split (f.expand S) where
  first := f.expand s.first
  second := f.expand s.second
  shift := t
  inhabited_first := by
    obtain ⟨p,hp⟩ := s.inhabited_first
    exact (f.nonempty p).mono (f.fiber_sub hp)
  inhabited_second := by
    obtain ⟨p,hp⟩ := s.inhabited_second
    exact (f.nonempty p).mono (f.fiber_sub hp)
  connected_first := conn
  connected_second := by
    rw [← f.expand_rotated s t rot]; exact connected_image conn _ (quarter_adj t)
  apart := Finset.disjoint_left.mpr (fun _ a b => Finset.disjoint_left.mp s.apart (f.fiber_of a).1 (f.fiber_of b).1)
  cover := by
    calc
      _ = f.expand (s.first ∪ s.second) := Finset.union_biUnion.symm
      _ = _ := congrArg f.expand s.cover
  rotated := f.expand_rotated s t rot

theorem parent_quarter (s : Split S) (t : Cell) (rot : f.RespectsRotation s t)
    {x : Cell} (hx : x∈f.expand s.first) : f.parent (quarter t x)=quarter s.shift (f.parent x) :=
  f.parent_of (rot _ (f.fiber_of hx).1 ▸ Finset.mem_image_of_mem _ (f.fiber_of hx).2)

/-- Replacing cells in two different legal splits preserves the parent
relations needed by the extremal obstruction. -/
noncomputable def refinement (u v : Split S) (r t : Cell) (ur : f.RespectsRotation u r)
    (vt : f.RespectsRotation v t) (cu : Connected (f.expand u.first)) (cv : Connected (f.expand v.first)) :
    RefinementMap u v (f.split u r ur cu) (f.split v t vt cv) where
  parent := f.parent
  onto p hp := by
    obtain ⟨z,hz⟩ := f.nonempty p
    exact ⟨z,f.fiber_sub hp hz,f.parent_of hz⟩
  board _ h := (f.fiber_of h).1
  first _ h := ⟨fun inFirst => (f.fiber_of inFirst).1,fun hp => f.fiber_sub hp (f.fiber_of h).2⟩
  otherFirst _ h := ⟨fun inFirst => (f.fiber_of inFirst).1,fun hp => f.fiber_sub hp (f.fiber_of h).2⟩
  step _ hx _ hy e := f.adjacent _ _ _ (f.fiber_of hx).2 _ (f.fiber_of hy).2 e
  halfTurn x hx := by
    let a := f.split u r ur cu
    let b := f.split v t vt cv
    have h₁ : x∈f.expand u.first := ((mem_core a b x).mp hx).1.1
    have h₂ : quarter r x∈f.expand v.first := (Finset.mem_inter.mp (quarter_core a b hx)).2
    change f.parent (quarter t (quarter r x))=quarter v.shift (quarter u.shift (f.parent x))
    rw [f.parent_quarter v t vt h₂,f.parent_quarter u r ur h₁]

end CellReplacement

/-! ## Moving vertices by a local refinement of the square lattice -/

/-- Maximum-coordinate distance on the lattice. -/
def gridDist (p q : Cell) : ℤ := max |p.1-q.1| |p.2-q.2|

private theorem rectangle_connected (l h : Cell) : Connected (Finset.Icc l h) := by
  let A := Finset.Icc l h
  have go (n : ℕ) : ∀ p∈A, p.1-l.1+(p.2-l.2) < n → Nonempty (Walk A l p) := by
    induction n with
    | zero =>
      intro p hp e
      obtain ⟨⟨lx,ly⟩,_⟩ := Finset.mem_Icc.mp hp
      omega
    | succ n ih =>
      intro p hp e
      obtain ⟨⟨lx,ly⟩,⟨ux,uy⟩⟩ := Finset.mem_Icc.mp hp
      by_cases ex : p.1=l.1
      · by_cases ey : p.2=l.2
        · obtain rfl : p=l := Prod.ext ex ey
          exact ⟨.nil hp⟩
        · let q : Cell := (p.1,p.2-1)
          have hq : q∈A := Finset.mem_Icc.mpr ⟨⟨lx,by dsimp [q]; omega⟩,⟨ux,by dsimp [q]; omega⟩⟩
          exact (ih q hq (by dsimp [q]; omega)).map fun w => w.snoc (.inr (.inr (.inl (by ext <;> simp [q])))) hp
      · let q : Cell := (p.1-1,p.2)
        have hq : q∈A := Finset.mem_Icc.mpr ⟨⟨by dsimp [q]; omega,ly⟩,⟨by dsimp [q]; omega,uy⟩⟩
        exact (ih q hq (by dsimp [q]; omega)).map fun w => w.snoc (.inl (by ext <;> simp [q])) hp
  have reach (p : Cell) (hp : p∈A) := go ((p.1-l.1+(p.2-l.2)).toNat+1) p hp (by omega)
  intro p hp q hq
  obtain ⟨a⟩ := reach p hp
  obtain ⟨b⟩ := reach q hq
  exact ⟨a.reverse.append b⟩

namespace Direction
/-- Use a direction and its counterclockwise perpendicular as a basis. -/
def fromAxes (d : Direction) (v : Cell) : Cell :=
  match d with
  | .east => v | .north => (-v.2,v.1) | .west => (-v.1,-v.2) | .south => (v.2,-v.1)

def forwardCoord (d : Direction) (v : Cell) : ℤ :=
  match d with
  | .east => v.1 | .north => v.2 | .west => -v.1 | .south => -v.2

private theorem axes_adj (d : Direction) (o a b : Cell) (e : Adjacent a b) :
    Adjacent (o+d.fromAxes a) (o+d.fromAxes b) := by
  rcases o with ⟨x,y⟩
  rcases a with ⟨u,v⟩
  rcases e with rfl|rfl|rfl|rfl <;> cases d <;> simp [fromAxes,Adjacent,Prod.mk_add_mk] <;> omega
end Direction

/-- A lattice displacement changing by at most one unit per unit of
maximum-coordinate distance. The actual refined centre is 21p+2·shift(p). -/
structure LatticeShift where
  shift : Cell → Cell
  lipschitz : ∀ p q, gridDist (shift p) (shift q) ≤ gridDist p q

namespace LatticeShift
variable (D : LatticeShift)

def center (p : Cell) : Cell := (21*p.1+2*(D.shift p).1,21*p.2+2*(D.shift p).2)

def armLength (p : Cell) (d : Direction) : ℤ :=
  10+d.forwardCoord (D.shift (d.step p)-D.shift p)

def arm (p : Cell) (d : Direction) : Finset Cell :=
  (Finset.Icc (0,-2) (D.armLength p d,2)).image (fun u => D.center p + d.fromAxes u)

def cells (p : Cell) : Finset Cell := Finset.univ.biUnion (D.arm p)

private theorem coordinate_change (p q : Cell) (r : ℤ) (h : gridDist p q≤r) :
    |(D.shift p).1-(D.shift q).1|≤r ∧ |(D.shift p).2-(D.shift q).2|≤r :=
  max_le_iff.mp ((D.lipschitz p q).trans h)

private theorem neighbor_distance (d : Direction) (p : Cell) : gridDist (d.step p) p=1 := by
  cases d <;> simp [gridDist,Direction.step]

theorem arm_bounds (p : Cell) (d : Direction) : 9≤D.armLength p d ∧ D.armLength p d≤11 := by
  obtain ⟨x,y⟩ := D.coordinate_change _ _ _ (neighbor_distance d p).le
  rw [abs_le] at x y
  cases d <;> dsimp [armLength,Direction.forwardCoord] at * <;> omega

theorem mem_arm (p : Cell) (d : Direction) (x : Cell) : x∈D.arm p d ↔
    ∃ a b : ℤ, 0≤a ∧ a≤D.armLength p d ∧ -2≤b ∧ b≤2 ∧ x=D.center p+d.fromAxes (a,b) := by
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,ha,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨⟨la,lb⟩,⟨ua,ub⟩⟩ := Finset.mem_Icc.mp ha
    exact ⟨a,b,la,ua,lb,ub,rfl⟩
  · rintro ⟨a,b,la,ua,lb,ub,rfl⟩
    exact Finset.mem_image.mpr ⟨(a,b),Finset.mem_Icc.mpr ⟨⟨la,lb⟩,⟨ua,ub⟩⟩,rfl⟩

private theorem arm_in (p : Cell) (d : Direction) : D.arm p d ⊆ D.cells p := fun _ h =>
  Finset.mem_biUnion.mpr ⟨d,Finset.mem_univ _,h⟩

private theorem center_in_arm (p : Cell) (d : Direction) : D.center p∈D.arm p d :=
  (D.mem_arm ..).mpr ⟨0,0,le_rfl,(show (0:ℤ)≤9 by decide).trans (D.arm_bounds p d).1,by decide,by decide,
    by cases d <;> simp [Direction.fromAxes]⟩

theorem center_mem (p : Cell) : D.center p∈D.cells p := D.arm_in p .east (D.center_in_arm p .east)

theorem cells_connected (p : Cell) : Connected (D.cells p) := by
  have join (x : Cell) (hx : x∈D.cells p) : Nonempty (Walk (D.cells p) (D.center p) x) := by
    obtain ⟨d,_,hd⟩ := Finset.mem_biUnion.mp hx
    have c : Connected (D.arm p d) := connected_image (rectangle_connected _ _) _ (d.axes_adj (D.center p))
    exact (c _ (D.center_in_arm p d) _ hd).map (·.weaken (D.arm_in p d))
  intro a ha b hb
  obtain ⟨w⟩ := join a ha
  obtain ⟨v⟩ := join b hb
  exact ⟨w.reverse.append v⟩

private theorem cell_bounds {p x : Cell} (h : x∈D.cells p) :
    |x.1-(D.center p).1|≤11 ∧ |x.2-(D.center p).2|≤11 ∧
    (|x.1-(D.center p).1|≤2 ∨ |x.2-(D.center p).2|≤2) := by
  obtain ⟨d,_,hd⟩ := Finset.mem_biUnion.mp h
  obtain ⟨a,b,al,au,bl,bu,rfl⟩ := (D.mem_arm p d _).mp hd
  have lim := (D.arm_bounds p d).2
  cases d <;> simp only [Direction.fromAxes,Prod.fst_add,Prod.snd_add,abs_le] <;> omega

private theorem front_bound (d : Direction) {p x : Cell} (hx : x∈D.cells p) :
    d.forwardCoord (x-D.center p)≤D.armLength p d := by
  obtain ⟨e,_,h⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨a,b,al,au,bl,bu,rfl⟩ := (D.mem_arm ..).mp h
  have lower := (D.arm_bounds p d).1
  cases d <;> cases e <;> dsimp [Direction.fromAxes,Direction.forwardCoord] <;> omega

theorem parents_touch {p q x y : Cell} (hx : x∈D.cells p) (hy : y∈D.cells q) (edge : x=y ∨ Adjacent x y) :
    p=q ∨ Adjacent p q := by
  obtain ⟨ax,ay,thin⟩ := D.cell_bounds hx
  obtain ⟨bx,by',_⟩ := D.cell_bounds hy
  have near : |x.1-y.1|≤1 ∧ |x.2-y.2|≤1 := by
    rcases edge with rfl|(rfl|rfl|rfl|rfl) <;> simp
  have offsets := D.coordinate_change p q _ le_rfl
  have av (z : ℤ) : |z|=z ∨ |z|= -z := by
    rcases le_total 0 z with h|h
    · exact .inl (abs_of_nonneg h)
    · exact .inr (abs_of_nonpos h)
  have i := av (p.1-q.1)
  have j := av (p.2-q.2)
  dsimp only [gridDist,center] at *
  simp only [abs_le,le_max_iff] at *
  have small : |p.1-q.1|≤1 ∧ |p.2-q.2|≤1 := by omega
  have aligned : p.1=q.1 ∨ p.2=q.2 := by omega
  rcases p with ⟨u,v⟩; rcases q with ⟨s,t⟩
  simp [Adjacent] at *
  omega

private theorem next_front (p : Cell) (d : Direction) :
    d.forwardCoord (D.center (d.step p)-D.center p)=2*D.armLength p d+1 ∧
    D.armLength (d.step p) d.opposite=D.armLength p d := by
  cases d <;> simp [center,armLength,Direction.forwardCoord,Direction.opposite,Direction.step] <;> omega

theorem cells_disjoint {p q : Cell} (ne : p≠q) : Disjoint (D.cells p) (D.cells q) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨d,rfl⟩ := unit_direction ((D.parents_touch hx hy (.inl rfl)).resolve_left ne)
  have a := D.front_bound d hx
  have b := D.front_bound d.opposite hy
  obtain ⟨gap,same⟩ := D.next_front p d
  rw [same] at b
  cases d <;> dsimp only [Direction.forwardCoord,Direction.opposite,Prod.fst_sub,Prod.snd_sub] at * <;> omega

theorem cells_touch {p q : Cell} (edge : Adjacent p q) :
    ∃ x∈D.cells p, ∃ y∈D.cells q, Adjacent x y := by
  obtain ⟨d,rfl⟩ := unit_direction edge
  let n := D.armLength p d
  let x := D.center p+d.fromAxes (n,0)
  have a : x∈D.arm p d := (D.mem_arm ..).mpr ⟨n,0,(show (0:ℤ)≤9 by decide).trans (D.arm_bounds p d).1,
    le_rfl,by decide,by decide,rfl⟩
  refine ⟨x,D.arm_in _ _ a,d.step x,D.arm_in _ d.opposite ?_,direction_adj d _⟩
  obtain ⟨gap,same⟩ := D.next_front p d
  have low := (D.arm_bounds p d).1
  obtain ⟨bx,by'⟩ := D.coordinate_change (d.step p) p _ (neighbor_distance d p).le
  rw [abs_le] at bx by'
  let b := d.opposite.left.forwardCoord (d.step x-D.center (d.step p))
  apply (D.mem_arm ..).mpr
  refine ⟨n,b,by dsimp [n]; omega,same.ge,?_,?_,?_⟩ <;>
    cases d <;> dsimp [n,b,x,Direction.opposite,Direction.left,Direction.fromAxes,Direction.forwardCoord,
      Direction.step,center,armLength] at * <;> first | (apply Prod.ext <;> dsimp <;> omega) | omega

def replacement : CellReplacement where
  fiber := D.cells
  nonempty p := ⟨D.center p,D.center_mem p⟩
  connected := D.cells_connected
  disjoint := fun _ _ h => D.cells_disjoint h
  adjacent := fun _ _ _ hx _ hy edge => D.parents_touch hx hy (.inr edge)

def Compatible (t : Cell) : Prop := ∀ p, D.shift (quarter t p)=quarter 0 (D.shift p)

def scaledShift (t : Cell) : Cell := (21*t.1,21*t.2)

theorem center_quarter (t : Cell) (h : D.Compatible t) (p : Cell) :
    D.center (quarter t p) = quarter (scaledShift t) (D.center p) := by
  unfold center
  rw [h]
  ext <;> dsimp [scaledShift,quarter] <;> omega

private theorem length_quarter (t : Cell) (h : D.Compatible t) (p : Cell) (d : Direction) :
    D.armLength (quarter t p) d.left = D.armLength p d := by
  have s : d.left.step (quarter t p)=quarter t (d.step p) := by
    cases d <;> ext <;> dsimp [Direction.step,Direction.left,quarter] <;> omega
  unfold armLength
  rw [s,h,h]
  cases d <;> dsimp [Direction.left,Direction.forwardCoord,quarter] <;> omega

private theorem arm_quarter (t : Cell) (h : D.Compatible t) (p : Cell) (d : Direction) :
    (D.arm p d).image (quarter (scaledShift t))=D.arm (quarter t p) d.left := by
  simp only [arm,Finset.image_image,D.length_quarter t h,D.center_quarter t h]
  apply congrArg (fun g : Cell → Cell => (Finset.Icc (0,-2) (D.armLength p d,2)).image g)
  funext x
  cases d <;> ext <;> dsimp [Direction.left,Direction.fromAxes,quarter] <;> omega

theorem cells_quarter (t : Cell) (h : D.Compatible t) (p : Cell) :
    (D.cells p).image (quarter (scaledShift t))=D.cells (quarter t p) := by
  ext y
  constructor
  · intro hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨d,_,dx⟩ := Finset.mem_biUnion.mp hx
    exact D.arm_in _ d.left (D.arm_quarter t h p d ▸ Finset.mem_image_of_mem _ dx)
  · intro hy
    obtain ⟨d,_,dy⟩ := Finset.mem_biUnion.mp hy
    have e : d.right.left=d := by cases d <;> rfl
    rw [← e,← D.arm_quarter t h] at dy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp dy
    exact Finset.mem_image_of_mem _ (D.arm_in p _ hx)

theorem expand_piece {A : Finset Cell} (conn : Connected A) : Connected (D.replacement.expand A) :=
  D.replacement.expand_connected A conn (fun _ _ _ _ e => D.cells_touch e)

def split {S : Finset Cell} (s : Split S) (rot : D.Compatible s.shift) :
    Split (D.replacement.expand S) := D.replacement.split s (scaledShift s.shift)
      (fun p _ => D.cells_quarter _ rot p) (D.expand_piece s.connected_first)

noncomputable def refinement {S : Finset Cell} (u v : Split S) (h : D.Compatible u.shift) (k : D.Compatible v.shift) :
    RefinementMap u v (D.split u h) (D.split v k) :=
  D.replacement.refinement u v _ _ (fun p _ => D.cells_quarter _ h p) (fun p _ => D.cells_quarter _ k p)
    (D.expand_piece u.connected_first) (D.expand_piece v.connected_first)

end LatticeShift


/-! ## Paths between separated filled obstacles -/

def outerBand (A : Finset Cell) : Finset Cell :=
  (A.biUnion fun p => Finset.Icc (p.1-1,p.2-1) (p.1+1,p.2+1)) \ A

private theorem band_mem (A : Finset Cell) (x : Cell) :
    x∈outerBand A ↔ x∉A ∧ ∃ a∈A, gridDist a x≤1 := by
  rw [outerBand,Finset.mem_sdiff,Finset.mem_biUnion,and_comm]
  apply and_congr_right; intro _
  apply exists_congr; intro a; apply and_congr_right; intro _
  simp only [Finset.mem_Icc,gridDist,max_le_iff,abs_le,Prod.le_def]
  omega

private theorem adj_distance_one {p q : Cell} (e : Adjacent p q) : gridDist p q=1 := by
  rcases e with rfl|rfl|rfl|rfl <;> simp [gridDist]

private theorem band_step (A B : Finset Cell) (dis : Disjoint B A) (sub : outerBand A⊆B)
    (s : CellSide) (owner : s.1∈B) (touch : s.2.step s.1∈A) :
    (moveSide B Direction.left s).2.step (moveSide B Direction.left s).1∈A ∧
      Nonempty (Walk (outerBand A) s.1 (moveSide B Direction.left s).1) := by
  rcases s with ⟨p,d⟩
  change p∈B at owner
  change d.step p∈A at touch
  have nearA (x : Cell) (small : gridDist (d.step p) x≤1) (hx : x∈B) : x∈outerBand A :=
    (band_mem ..).mpr ⟨fun h => Finset.disjoint_left.mp dis hx h,_,touch,small⟩
  have inA (x : Cell) (small : gridDist (d.step p) x≤1) (hx : x∉B) : x∈A := by
    by_contra h
    exact hx (sub ((band_mem ..).mpr ⟨h,_,touch,small⟩))
  have n₀ : gridDist (d.step p) p≤1 := (adj_distance_one (adjacent_reverse (direction_adj d p))).le
  have n₁ : gridDist (d.step p) (d.left.step p)≤1 := by cases d <;> simp [gridDist,Direction.step,Direction.left]
  have n₂ : gridDist (d.step p) (d.step (d.left.step p))≤1 := by cases d <;> simp [gridDist,Direction.step,Direction.left]
  have w := Walk.nil (nearA p n₀ owner)
  by_cases a : d.left.step p∈B
  · have w₁ := w.snoc (direction_adj d.left p) (nearA _ n₁ a)
    by_cases b : d.step (d.left.step p)∈B
    · have back : d.left.opposite.step (d.step (d.left.step p))=d.step p := by
        rw [half_shift d d.left,reverse_native]
      simpa only [moveSide,a,b,not_true_eq_false,ite_false,back] using
        And.intro touch (Nonempty.intro (w₁.snoc (direction_adj d _) (nearA _ n₂ b)))
    · simpa [moveSide,a,b] using And.intro (inA _ n₂ b) (Nonempty.intro w₁)
  · simpa [moveSide,a] using And.intro (inA _ n₁ a) (Nonempty.intro w)

/-- Sites on the same exterior side of a finite connected obstacle can be
joined by a side-connected walk staying at distance one from that obstacle,
even when the outline has diagonal contacts. -/
theorem outerBand_walk {A : Finset Cell} (conn : Connected A) {p q : Cell}
    (outside : EmptyReach A p q) (nearP : ∃ a∈A, Adjacent p a) (nearQ : ∃ a∈A, Adjacent q a) :
    Nonempty (Walk (outerBand A) p q) := by
  obtain ⟨E,apart,⟨v⟩⟩ := outside
  let B := E ∪ outerBand A
  have dis : Disjoint B A := Finset.disjoint_union_left.mpr ⟨apart,Finset.disjoint_left.mpr
    (fun _ h => ((band_mem ..).mp h).1)⟩
  obtain ⟨_,pa,ea⟩ := nearP
  obtain ⟨d,rfl⟩ := unit_direction ea
  obtain ⟨_,qb,eb⟩ := nearQ
  obtain ⟨e,rfl⟩ := unit_direction eb
  let s : CellSide := (p,d)
  let t : CellSide := (q,e)
  have inside : Walk B s.1 t.1 := v.weaken Finset.subset_union_left
  have out : EmptyReach B (d.step p) (e.step q) := ⟨A,dis.symm,conn _ pa _ qb⟩
  obtain ⟨n,eq⟩ := same_circuit_of_paths s t inside out
  let next := moveSide B Direction.left
  have trace (k : ℕ) : let z := next^[k] s
      isBoundarySide B z ∧ z.2.step z.1∈A ∧ Nonempty (Walk (outerBand A) p z.1) := by
    induction k with
    | zero =>
      have h : isBoundarySide B s := ⟨inside.start_mem,fun b => Finset.disjoint_left.mp dis b pa⟩
      exact ⟨h,pa,⟨.nil ((band_mem A p).mpr ⟨fun a => Finset.disjoint_left.mp dis inside.start_mem a,
        _,pa,(adj_distance_one (adjacent_reverse (direction_adj d p))).le⟩)⟩⟩
    | succ k ih =>
      obtain ⟨hb,ha,⟨w⟩⟩ := ih
      obtain ⟨hc,⟨u⟩⟩ := band_step A B dis Finset.subset_union_right (next^[k] s) hb.1 ha
      rw [Function.iterate_succ_apply']
      exact ⟨moveSide_valid B hb _ (.inl rfl),hc,⟨w.append u⟩⟩
  have w := (trace n).2.2
  change next^[n] s=t at eq
  rw [eq] at w
  exact w

theorem outside_filledCells {A : Finset Cell} {p : Cell} (hp : p∉filledCells A) : ExteriorCell (filledCells A) p := by
  have ext : ExteriorCell A p := by simpa using hp
  intro E
  obtain ⟨q,far,B,dis,⟨w⟩⟩ := ext E
  refine ⟨q,far,?_⟩
  have lift {x y : Cell} (v : Walk B x y) (h : ExteriorCell A x) :
      ExteriorCell A y ∧ EmptyReach (filledCells A) x y := by
    induction v with
    | nil hx => exact ⟨h,empty_refl (by simpa using h)⟩
    | @snoc a b v ab hb ih =>
      have ea := empty_edge (fun h => Finset.disjoint_left.mp dis v.end_mem h) (fun h => Finset.disjoint_left.mp dis hb h) ab
      have eb := exterior_of_reach (empty_reverse ea) ih.1
      exact ⟨eb,empty_snoc ih.2 ab (by simpa using eb)⟩
  exact (lift w ext).2

/-- A finite walk in a potentially infinite permitted set. -/
def GridRoute (P : Cell → Prop) (p q : Cell) : Prop := ∃ A : Finset Cell, (∀ a∈A, P a) ∧ Nonempty (Walk A p q)

namespace GridRoute
variable {P : Cell → Prop} {p q r : Cell}

theorem refl (hp : P p) : GridRoute P p p :=
  ⟨{p},fun _ hx => Finset.mem_singleton.mp hx ▸ hp,⟨.nil (Finset.mem_singleton_self p)⟩⟩

theorem snoc (h : GridRoute P p q) (e : Adjacent q r) (hr : P r) : GridRoute P p r := by
  obtain ⟨A,ok,⟨w⟩⟩ := h
  refine ⟨insert r A,?_,⟨(w.weaken (Finset.subset_insert ..)).snoc e (Finset.mem_insert_self ..)⟩⟩
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl|h <;> first | exact hr | exact ok _ h

theorem trans (h : GridRoute P p q) (g : GridRoute P q r) : GridRoute P p r := by
  obtain ⟨A,ha,⟨u⟩⟩ := h
  obtain ⟨B,hb,⟨v⟩⟩ := g
  refine ⟨A∪B,fun x hx => (Finset.mem_union.mp hx).elim (ha x) (hb x),
    ⟨(u.weaken Finset.subset_union_left).append (v.weaken Finset.subset_union_right)⟩⟩

theorem at_end (h : GridRoute P p q) : P q := by
  obtain ⟨A,ha,⟨w⟩⟩ := h
  exact ha q w.end_mem

end GridRoute

/-- The complement of any family of separated, connected, hole-filled
finite obstacles is side-connected. No local finiteness assumption is needed. -/
theorem route_around_obstacles {ι : Type*} (A : ι → Finset Cell) (conn : ∀ i, Connected (A i))
    (solid : ∀ i x, x∉A i → ExteriorCell (A i) x)
    (apart : ∀ i j, i≠j → ∀ a∈A i, ∀ b∈A j, 1<gridDist a b)
    {p q : Cell} (hp : ∀ i, p∉A i) (hq : ∀ i, q∉A i) :
    GridRoute (fun z => ∀ i, z∉A i) p q := by
  classical
  let free (z : Cell) := ∀ i, z∉A i
  let reach := GridRoute free p
  let l := (min p.1 q.1,min p.2 q.2)
  let h := (max p.1 q.1,max p.2 q.2)
  have a : p∈Finset.Icc l h := Finset.mem_Icc.mpr ⟨⟨min_le_left ..,min_le_left ..⟩,⟨le_max_left ..,le_max_left ..⟩⟩
  have b : q∈Finset.Icc l h := Finset.mem_Icc.mpr ⟨⟨min_le_right ..,min_le_right ..⟩,⟨le_max_right ..,le_max_right ..⟩⟩
  obtain ⟨walk⟩ := rectangle_connected l h p a q b
  have follow {z : Cell} (w : Walk (Finset.Icc l h) p z) :
      (free z → reach z) ∧ (∀ i, z∈A i → ∃ x, reach x ∧ ∃ a∈A i, Adjacent x a) := by
    induction w with
    | nil => exact ⟨fun _ => GridRoute.refl hp,fun i bad => (hp i bad).elim⟩
    | @snoc x y w edge _ ih =>
      constructor
      · intro fy
        by_cases fx : free x
        · exact (ih.1 fx).snoc edge fy
        · obtain ⟨i,hx⟩ := not_forall_not.mp fx
          obtain ⟨k,old,start⟩ := ih.2 i hx
          have away := exterior_connected (solid i k (old.at_end i)) (solid i y (fy i))
          have band := outerBand_walk (conn i) away start ⟨x,hx,adjacent_reverse edge⟩
          apply old.trans ⟨outerBand (A i),?_,band⟩
          intro z hz j hj
          obtain ⟨out,k,hk,near⟩ := (band_mem ..).mp hz
          by_cases eq : i=j
          · exact out (eq ▸ hj)
          · exact (apart _ _ eq _ hk _ hj).not_ge near
      · intro i hy
        by_cases fx : free x
        · exact ⟨x,ih.1 fx,y,hy,edge⟩
        · obtain ⟨j,hx⟩ := not_forall_not.mp fx
          have eq : j=i := by
            by_contra n
            exact (apart _ _ n _ hx _ hy).ne' (adj_distance_one edge)
          exact eq ▸ ih.2 j hx
  exact (follow walk).1 hq



private theorem gridDist_symm (a b : Cell) : gridDist a b=gridDist b a := by simp [gridDist,abs_sub_comm]
private theorem gridDist_self (a : Cell) : gridDist a a=0 := by simp [gridDist]
private theorem gridDist_nonneg (a b : Cell) : 0≤gridDist a b := (abs_nonneg _).trans (le_max_left ..)
private theorem gridDist_triangle (a b c : Cell) : gridDist a c≤gridDist a b+gridDist b c := by
  have h (p q : Cell) : |p.1-q.1|≤gridDist p q ∧ |p.2-q.2|≤gridDist p q := ⟨le_max_left ..,le_max_right ..⟩
  obtain ⟨xa,ya⟩ := h a b
  obtain ⟨xb,yb⟩ := h b c
  exact max_le ((abs_sub_le ..).trans (add_le_add xa xb)) ((abs_sub_le ..).trans (add_le_add ya yb))

private theorem gridDist_quarter (t a b : Cell) : gridDist (quarter t a) (quarter t b)=gridDist a b := by
  simp only [gridDist,quarter,sub_sub_sub_cancel_left,add_sub_add_left_eq_sub]
  rw [abs_sub_comm b.2 a.2,max_comm]

private def directedStep (d : Direction) (n : ℤ) : Cell := d.fromAxes (n,0)

private theorem directed_dist (d : Direction) (a b : ℤ) :
    gridDist (directedStep d a) (directedStep d b)=|a-b| := by
  have e : -a+b= -(a-b) := by omega
  cases d <;> simp [directedStep,Direction.fromAxes,gridDist,e] <;> exact abs_sub_comm b a

private theorem directed_zero (d : Direction) : directedStep d 0=0 := by cases d <;> simp [directedStep,Direction.fromAxes]
private theorem directed_norm (d : Direction) (n : ℤ) (h : 0≤n) : gridDist (directedStep d n) 0=n := by
  rw [← directed_zero d,directed_dist,sub_zero,abs_of_nonneg h]
private theorem directed_rotate (d : Direction) (n : ℤ) : directedStep d.left n=quarter 0 (directedStep d n) := by
  cases d <;> simp [Direction.left,Direction.fromAxes,directedStep,quarter]

/-- Disjoint lattice neighbourhoods where one deformation is to act. Each
centre has a specified direction. The set of centres can be infinite. -/
structure LocalMotions where
  sites : Set Cell
  direction : Cell → Direction
  radius : ℤ
  positive : 0<radius
  separated : ∀ a∈sites, ∀ b∈sites, a≠b → 2*radius≤gridDist a b

namespace LocalMotions
variable (g : LocalMotions)

def Active (p : Cell) : Prop := ∃ a∈g.sites, gridDist a p<g.radius

noncomputable def value (p : Cell) : Cell := by
  classical
  exact if h : g.Active p then
    let a := Classical.choose h
    (g.direction a).fromAxes (g.radius-gridDist a p,0)
  else 0

theorem value_at {a p : Cell} (ha : a∈g.sites) (hp : gridDist a p<g.radius) :
    g.value p=(g.direction a).fromAxes (g.radius-gridDist a p,0) := by
  have h : g.Active p := ⟨a,ha,hp⟩
  simp only [value,dite_eq_left h]
  obtain ⟨hb,near⟩ := Classical.choose_spec h
  have eq : Classical.choose h=a := by
    by_contra ne
    have gap := g.separated _ hb _ ha ne
    have tri := gridDist_triangle (Classical.choose h) p a
    rw [gridDist_symm p a] at tri
    omega
  rw [eq]

theorem value_away {p : Cell} (away : ¬g.Active p) : g.value p=0 := by simp [value,away]

theorem nonexpanding (p q : Cell) : gridDist (g.value p) (g.value q) ≤ gridDist p q := by
  have single (p q a : Cell) (ha : a∈g.sites) (hp : gridDist a p<g.radius) (away : ¬g.Active q) :
      gridDist (g.value p) (g.value q)≤gridDist p q := by
    have far : g.radius≤gridDist a q := le_of_not_gt (fun h => away ⟨a,ha,h⟩)
    rw [g.value_at ha hp,g.value_away away]
    rw [show (g.direction a).fromAxes (g.radius-gridDist a p,0)=directedStep (g.direction a) (g.radius-gridDist a p) from rfl,
      directed_norm _ _ (by omega)]
    have tri := gridDist_triangle a p q
    omega
  by_cases ap : g.Active p
  · obtain ⟨a,ha,pa⟩ := ap
    by_cases aq : g.Active q
    · obtain ⟨b,hb,qb⟩ := aq
      rw [g.value_at ha pa,g.value_at hb qb]
      change gridDist (directedStep _ _) (directedStep _ _)≤_
      by_cases eq : a=b
      · subst b
        rw [directed_dist,abs_le]
        have x := gridDist_triangle a p q
        have y := gridDist_triangle a q p
        rw [gridDist_symm q p] at y
        omega
      · have gap := g.separated a ha b hb eq
        have ab := gridDist_triangle a p b
        have pq := gridDist_triangle p q b
        rw [gridDist_symm q b] at pq
        apply (gridDist_triangle _ 0 _).trans
        rw [directed_norm _ _ (by omega),gridDist_symm 0 _,directed_norm _ _ (by omega)]
        omega
    · exact single p q a ha pa aq
  · by_cases aq : g.Active q
    · obtain ⟨b,hb,near⟩ := aq
      simpa only [gridDist_symm (g.value q) (g.value p),gridDist_symm q p] using single q p b hb near ap
    · rw [g.value_away ap,g.value_away aq,gridDist_self]
      exact gridDist_nonneg .. 

noncomputable def warp : LatticeShift := ⟨g.value,g.nonexpanding⟩

def Respects (t : Cell) : Prop :=
  (∀ p, quarter t p∈g.sites ↔ p∈g.sites) ∧ ∀ p∈g.sites, g.direction (quarter t p)=(g.direction p).left

theorem compatible (t : Cell) (rot : g.Respects t) : g.warp.Compatible t := by
  intro p
  change g.value (quarter t p)=quarter 0 (g.value p)
  by_cases h : g.Active p
  · obtain ⟨a,ha,d⟩ := h
    rw [g.value_at ((rot.1 a).mpr ha) (by rwa [gridDist_quarter t a p]),
      g.value_at ha d,gridDist_quarter,rot.2 a ha]
    exact directed_rotate .. 
  · have away : ¬g.Active (quarter t p) := by
      rintro ⟨b,hb,near⟩
      let a := unquarter t b
      have e : quarter t a=b := quarter_unquarter t b
      rw [← e] at hb near
      exact h ⟨a,(rot.1 _).mp hb,by rwa [gridDist_quarter] at near⟩
    rw [g.value_away h,g.value_away away]
    rfl

theorem moved_center (a : Cell) (ha : a∈g.sites) :
    g.warp.center a = (21*a.1+2*((g.direction a).fromAxes (g.radius,0)).1,
      21*a.2+2*((g.direction a).fromAxes (g.radius,0)).2) := by
  change (21*a.1+2*(g.value a).1,21*a.2+2*(g.value a).2)=_
  rw [g.value_at ha (by rw [gridDist_self]; exact g.positive),gridDist_self,sub_zero]

theorem fixed_center (a : Cell) (quiet : ¬g.Active a) : g.warp.center a=(21*a.1,21*a.2) := by
  change (21*a.1+2*(g.value a).1,21*a.2+2*(g.value a).2)=_
  simp [g.value_away quiet]

end LocalMotions

open Complex

/-- Physical translations generated by the two quarter-turns and their inverses. -/
def periodVector (r s l : Cell) : Cell := l.1 • (s-r) + l.2 • (quarter 0 (s-r))

/-- The two families of actual placements in the original integer grid. -/
def placed (r s : Cell) (j : Cell × Bool) (p : Cell) : Cell :=
  (if j.2 then quarter r p else p)+periodVector r s j.1

private def evenSite (l : Cell) : Cell := (-l.1+l.2,-l.1-l.2)
private def siteOf (j : Cell × Bool) : Cell := evenSite j.1 + if j.2 then (1,0) else 0

private theorem site_injective : Function.Injective siteOf := by
  rintro ⟨⟨m,n⟩,b⟩ ⟨⟨p,q⟩,c⟩ h
  have x := congrArg Prod.fst h
  have y := congrArg Prod.snd h
  cases b <;> cases c <;> simp [siteOf,evenSite] at * <;> omega

private theorem coordinate_sub (p q : Cell) : coordinate (p-q)=coordinate p-coordinate q := by
  simp [coordinate]; ring

private theorem coordinate_period (r s l : Cell) :
    coordinate (periodVector r s l)=coordinate l*(coordinate s-coordinate r) := by
  rw [periodVector,coord_add,coord_zsmul,coord_zsmul,coord_quarter,coordinate_sub]
  simp [coordinate]; ring

private theorem evenSite_coord (l : Cell) : coordinate (evenSite l)=(-1-I)*coordinate l := by
  apply Complex.ext <;> simp [coordinate,evenSite,Complex.mul_re,Complex.mul_im] ; ring

private theorem twice_vertex (p : Cell) : coordinate (gridPoint .vertex p)=2*coordinate p := by
  simp [gridPoint,coordinate]; ring

private theorem vertex_packed {A : Finset Cell} (k t : Cell) {p : Cell} (hp : p∈A) :
    gridPackingChart k (t+t) (2*coordinate p)∈packedGrid A k t := by
  rw [← twice_vertex]
  exact ⟨_,drawing_center (subset_filledCells _ ((mem_doubledBoard A .vertex p).mpr hp)),rfl⟩

private theorem chart_placement (r s : Cell) (hr : r≠s) (j : Cell × Bool) (p : Cell) :
    let f := gridPackingChart (paired r s 0) (r+r)
    f (2*coordinate (placed r s j p))=place (siteOf j) (f (2*coordinate p)) := by
  let k := paired r s 0
  let h := coordinate s-coordinate r
  let d := coordinate (quarter (r+r) k)-coordinate k
  have e : coordinate k=I*coordinate r+coordinate s := by
    change coordinate (quarter s (quarter r 0))=_
    rw [coord_quarter,coord_quarter]; simp [coordinate]
  have den : d=(I-1)*h := by
    dsimp only [d,h]
    rw [coord_quarter,e,coord_add,mul_add,← mul_assoc I I,I_mul_I]; ring
  have ni : I-1≠0 := by intro h; have := congrArg Complex.im h; simp at this
  have ne : d≠0 := by rw [den]; exact mul_ne_zero ni (sub_ne_zero.mpr (fun e => hr (coordinate_injective e).symm))
  have inv : (-1-I)*d=2*h := by
    rw [den]; rw [← mul_assoc]; congr 1; apply Complex.ext <;> norm_num [Complex.mul_re,Complex.mul_im]
  have tr (l : Cell) (z : ℂ) : (z+2*coordinate (periodVector r s l)-coordinate k)/d=
      coordinate (evenSite l)+(z-coordinate k)/d := by
    rw [evenSite_coord,coordinate_period]
    change (z+2*(coordinate l*h)-coordinate k)/d = (-1-I)*coordinate l+(z-coordinate k)/d
    field_simp [ne]
    linear_combination (coordinate l) * (Eq.symm inv)
  have rot (z : ℂ) : (I*z+2*coordinate r-coordinate k)/d=1+I*((z-coordinate k)/d) := by
    field_simp [ne]
    dsimp only [d]; rw [coord_quarter,coord_add]; ring
  rcases j with ⟨l,b⟩
  have ev : evenIndex (evenSite l) := by dsimp [evenIndex,evenSite]; omega
  have od : ¬evenIndex (evenSite l+(1,0)) := by dsimp [evenIndex,evenSite]; omega
  cases b
  · change (2*coordinate (p+periodVector r s l)-coordinate k)/d=place (evenSite l+0) _
    rw [coord_add,mul_add,tr,add_zero]; simp [place,ev,gridPackingChart,d,k]
  · change (2*coordinate (quarter r p+periodVector r s l)-coordinate k)/d=place (evenSite l+(1,0)) _
    rw [coord_add,mul_add,tr,coord_quarter,show 2*(I*coordinate p+coordinate r)=I*(2*coordinate p)+2*coordinate r by ring,rot]
    simp [place,od,coordinate,gridPackingChart,d,k]; ring

/-- The original grid cells in the translated and quarter-turned families are
pairwise disjoint. This uses the physical translations, without coordinate
changes or any assumption that the line of centres follows a grid axis. -/
theorem physical_grid_packing (A : Finset Cell) (non : A.Nonempty) (conn : Connected A)
    (r s : Cell) (hr : r≠s) (sym : ∀ p∈A, paired r s p∈A) (free : Disjoint A (A.image (quarter r))) :
    Pairwise (fun i j : Cell × Bool => Disjoint (A.image (placed r s i)) (A.image (placed r s j))) := by
  let k := paired r s 0
  have skew (p : Cell) : k-p=paired r s p := by ext <;> dsimp [k,paired,quarter] <;> omega
  have pack := grid_packing A non conn k r (fun p hp => skew p ▸ sym p hp) free
  intro i j ne
  apply Finset.disjoint_left.mpr
  intro x xi xj
  have inCopy (h : Cell × Bool) (hx : x∈A.image (placed r s h)) :
      gridPackingChart k (r+r) (2*coordinate x)∈packingCopy (packedGrid A k r) (siteOf h) := by
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨_,vertex_packed k r hp,(chart_placement r s hr h p).symm⟩
  exact Set.disjoint_left.mp (pack (fun e => ne (site_injective e))) (inCopy i xi) (inCopy j xj)



/-- All lattice points within the given maximum-coordinate distance. -/
def halo (A : Finset Cell) (r : ℤ) : Finset Cell :=
  A.biUnion fun p => Finset.Icc (p.1-r,p.2-r) (p.1+r,p.2+r)

theorem mem_halo (A : Finset Cell) (r : ℤ) (x : Cell) : x∈halo A r ↔ ∃ p∈A, gridDist p x≤r := by
  rw [halo,Finset.mem_biUnion]; apply exists_congr; intro p; apply and_congr_right; intro _
  simp only [Finset.mem_Icc,Prod.le_def,gridDist,max_le_iff,abs_le]; omega

private theorem halo_sub (A : Finset Cell) {r : ℤ} (hr : 0≤r) : A⊆halo A r :=
  fun a ha => (mem_halo ..).mpr ⟨a,ha,gridDist_self a ▸ hr⟩

theorem halo_connected (A : Finset Cell) (conn : Connected A) {r : ℤ} (hr : 0≤r) : Connected (halo A r) := by
  have join (x : Cell) (hx : x∈halo A r) : ∃ p∈A, Nonempty (Walk (halo A r) p x) := by
    obtain ⟨p,hp,h⟩ := Finset.mem_biUnion.mp hx
    let B := Finset.Icc (p.1-r,p.2-r) (p.1+r,p.2+r)
    have c : p∈B := Finset.mem_Icc.mpr ⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩⟩
    exact ⟨p,hp,(rectangle_connected _ _ p c x h).map (·.weaken (fun _ k => Finset.mem_biUnion.mpr ⟨p,hp,k⟩))⟩
  intro x hx y hy
  obtain ⟨p,hp,⟨w⟩⟩ := join x hx
  obtain ⟨q,hq,⟨v⟩⟩ := join y hy
  obtain ⟨u⟩ := conn p hp q hq
  exact ⟨(w.reverse.append (u.weaken (halo_sub A hr))).append v⟩

private theorem filled_mono {A B : Finset Cell} (sub : A⊆B) : filledCells A ⊆ filledCells B := by
  intro x hx; rw [mem_filledCells] at hx ⊢; intro out; apply hx
  intro E; obtain ⟨y,ny,D,dis,w⟩ := out E
  exact ⟨y,ny,D,Finset.disjoint_left.mpr (fun _ h k => Finset.disjoint_left.mp dis h (sub k)),w⟩

private def translateEquiv (d : Cell) : Cell ≃ Cell where
  toFun p := p+d
  invFun p := p-d
  left_inv _ := add_sub_cancel_right ..
  right_inv _ := sub_add_cancel ..

private theorem translate_adj (d a b : Cell) (h : Adjacent a b) : Adjacent (a+d) (b+d) := by
  simpa [Direction.fromAxes,add_comm] using Direction.axes_adj .east d a b h

private theorem filled_translate (A : Finset Cell) (d : Cell) :
    (filledCells A).image (·+d)=filledCells (A.image (·+d)) :=
  filled_image A (translateEquiv d) (translate_adj d) (by
    intro a b e; change Adjacent (a-d) (b-d); simpa only [sub_eq_add_neg] using translate_adj (-d) a b e)

/-- Filling holes cannot use up the buffer around the original set. -/
theorem halo_filled (A : Finset Cell) (r : ℤ) : halo (filledCells A) r ⊆ filledCells (halo A r) := by
  intro b hb
  obtain ⟨a,ha,h⟩ := (mem_halo ..).mp hb
  let d := b-a
  have e : a+d=b := by simp [d]
  have sub : A.image (·+d)⊆halo A r := by
    intro z hz; obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
    apply (mem_halo ..).mpr ⟨p,hp,?_⟩
    simpa [gridDist,d,abs_sub_comm] using h
  apply filled_mono sub
  rw [← filled_translate,← e]
  exact Finset.mem_image_of_mem _ ha

private theorem halo_twice (A : Finset Cell) (a b : ℤ) : halo (halo A a) b ⊆ halo A (a+b) := by
  intro z hz; obtain ⟨y,hy,dy⟩ := (mem_halo ..).mp hz
  obtain ⟨x,hx,dx⟩ := (mem_halo ..).mp hy
  exact (mem_halo ..).mpr ⟨x,hx,(gridDist_triangle ..).trans (add_le_add dx dy)⟩

private theorem halo_image (A : Finset Cell) (r : ℤ) (f : Cell ≃ Cell)
    (iso : ∀ a b, gridDist (f a) (f b)=gridDist a b) : (halo A r).image f=halo (A.image f) r := by
  ext x; obtain ⟨y,rfl⟩ := f.surjective x
  constructor
  · intro h; obtain ⟨z,hz,eq⟩ := Finset.mem_image.mp h
    obtain rfl := f.injective eq
    obtain ⟨a,ha,k⟩ := (mem_halo ..).mp hz
    exact (mem_halo ..).mpr ⟨f a,Finset.mem_image_of_mem f ha,by rwa [iso]⟩
  · intro h; obtain ⟨b,hb,k⟩ := (mem_halo ..).mp h
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hb
    exact Finset.mem_image_of_mem _ ((mem_halo ..).mpr ⟨_,ha,(iso ..) ▸ k⟩)

private theorem halo_quarter (A : Finset Cell) (n : ℤ) (t : Cell) :
    (halo A n).image (quarter t)=halo (A.image (quarter t)) n :=
  halo_image A n (quarterEquiv t) (gridDist_quarter t)

private theorem place_dist (r s : Cell) (j : Cell × Bool) (a b : Cell) :
    gridDist (placed r s j a) (placed r s j b)=gridDist a b := by
  rcases j with ⟨l,b'⟩
  cases b' <;> simp only [placed,Bool.false_eq_true,ite_false,ite_true]
  · simp [gridDist]
  · simpa only [gridDist,Prod.fst_add,Prod.snd_add,add_sub_add_right_eq_sub] using gridDist_quarter r a b

private theorem place_surj (r s : Cell) (j : Cell × Bool) : Function.Surjective (placed r s j) := by
  intro x; rcases j with ⟨l,b⟩
  cases b
  · exact ⟨x-periodVector r s l,by simp [placed]⟩
  · exact ⟨unquarter r (x-periodVector r s l),by simp [placed]⟩

/-- The filled ten-cell neighbourhoods of all physical copies are separated
by more than thirty cells if the original quarter-turn clears one hundred. -/
theorem buffered_physical_packing (A : Finset Cell) (non : A.Nonempty) (conn : Connected A)
    (r s : Cell) (ne : r≠s) (sym : ∀ p∈A, paired r s p∈A)
    (clear : ∀ p∈A, ∀ q∈A.image (quarter r), 100<gridDist p q) :
    ∀ i j : Cell × Bool, i≠j →
      ∀ x∈(filledCells (halo A 10)).image (placed r s i),
      ∀ y∈(filledCells (halo A 10)).image (placed r s j), 30<gridDist x y := by
  let B := halo A 40
  let C := filledCells B
  have symA : (A.image (quarter r)).image (quarter s)=A := by
    rw [Finset.image_image]
    change A.image (paired r s)=A
    ext x; constructor
    · intro h; obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h; exact sym a ha
    · intro h; exact Finset.mem_image.mpr ⟨_,sym x h,paired_twice r s x⟩
  have bsImage : (B.image (quarter r)).image (quarter s)=B := by
    change ((halo A 40).image (quarter r)).image (quarter s)=halo A 40
    rw [halo_quarter,halo_quarter,symA]
  have cs : (C.image (quarter r)).image (quarter s)=C := by
    change ((filledCells B).image (quarter r)).image (quarter s)=filledCells B
    rw [fill_quarter,fill_quarter,bsImage]
  have bs : Disjoint B (B.image (quarter r)) := by
    rw [show B.image (quarter r)=halo (A.image (quarter r)) 40 from halo_quarter ..]
    apply Finset.disjoint_left.mpr
    intro z hz hw
    obtain ⟨p,hp,a⟩ := (mem_halo ..).mp hz
    obtain ⟨q,hq,b⟩ := (mem_halo ..).mp hw
    have tri := gridDist_triangle p z q
    rw [gridDist_symm z q] at tri
    have far := clear p hp q hq
    omega
  have bn : B.Nonempty := non.mono (halo_sub A (by decide))
  have bc : Connected B := halo_connected A conn (by decide)
  have csFree : Disjoint C (C.image (quarter r)) := by
    change Disjoint (filledCells B) ((filledCells B).image (quarter r))
    rw [fill_quarter]
    apply Finset.disjoint_left.mpr; intro p h h'
    exact Set.disjoint_left.mp (holeFill_quarter_disjoint B r bn bc bs) ((mem_filledCells ..).mp h) ((mem_filledCells ..).mp h')
  have pack := physical_grid_packing C (bn.mono (subset_filledCells B)) (filledCells_connected B bc) r s ne
    (fun p hp => cs ▸ Finset.mem_image_of_mem (quarter s) (Finset.mem_image_of_mem (quarter r) hp)) csFree
  have margin : halo (filledCells (halo A 10)) 30 ⊆ C :=
    (halo_filled (halo A 10) 30).trans (filled_mono (halo_twice A 10 30))
  intro i j ij x hx y hy
  by_contra! d
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨z,e⟩ := place_surj r s i (placed r s j q)
  rw [← e,place_dist] at d
  have left : placed r s j q∈C.image (placed r s i) := by
    rw [← e]; exact Finset.mem_image_of_mem _ (margin ((mem_halo ..).mpr ⟨p,hp,d⟩))
  exact Finset.disjoint_left.mp (pack ij) left (Finset.mem_image_of_mem _ (margin (halo_sub _ (by decide) hq)))



namespace Template
set_option maxRecDepth 16384

def base (p : Cell) : Cell := (2001*p.1,2001*p.2)
def square (p : Cell) (a : ℤ) : Finset Cell := Finset.Icc ((base p).1-a,(base p).2-a) ((base p).1+a,(base p).2+a)
def point (p : Cell) (d : Direction) (a t : ℤ) : Cell := base p+d.fromAxes (a,t)
def spur (p : Cell) (d : Direction) (t : ℤ) := (Finset.Icc (0:ℤ) 1000).image (fun a => point p d a t)
def thin (T : Finset Cell) (p : Cell) : Finset Cell :=
  square p 500 ∪ Finset.univ.biUnion (fun d : Direction => spur p d 400 ∪ (if d.step p∈T then spur p d 0 else ∅))

private theorem square_spec (p x : Cell) (a : ℤ) : x∈square p a ↔ |x.1-(base p).1|≤a ∧ |x.2-(base p).2|≤a := by
  simp only [square,Finset.mem_Icc,Prod.le_def,abs_le]; omega

theorem thin_spec (T : Finset Cell) (p x : Cell) : x∈thin T p ↔ x∈square p 500 ∨
    ∃ d a t, 0≤a ∧ a≤1000 ∧ (t=400 ∨ (d.step p∈T ∧ t=0)) ∧ x=point p d a t := by
  classical
  simp only [thin,Finset.mem_union,Finset.mem_biUnion,Finset.mem_univ,true_and,spur,Finset.mem_image,Finset.mem_Icc]
  constructor
  · rintro (h|⟨d,h⟩)
    · exact .inl h
    · right
      rcases h with ⟨a,⟨lo,hi⟩,rfl⟩|h
      · exact ⟨d,a,400,lo,hi,.inl rfl,rfl⟩
      · split_ifs at h with hd
        · obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
          obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp ha
          exact ⟨d,a,0,lo,hi,.inr ⟨hd,rfl⟩,rfl⟩
        · simp at h
  · rintro (h|⟨d,a,t,lo,hi,ht,rfl⟩)
    · exact .inl h
    · right; refine ⟨d,?_⟩
      rcases ht with rfl|⟨hd,rfl⟩
      · exact .inl ⟨a,⟨lo,hi⟩,rfl⟩
      · right; rw [ite_eq_left hd]; exact Finset.mem_image.mpr ⟨a,Finset.mem_Icc.mpr ⟨lo,hi⟩,rfl⟩

private theorem root (p : Cell) : base p∈square p 500 := (square_spec ..).mpr (by simp)

private theorem base_line (p : Cell) (d : Direction) {t : ℤ} (ht : t=400 ∨ t=0) : point p d 0 t∈square p 500 := by
  apply (square_spec ..).mpr; rcases ht with rfl|rfl <;> cases d <;> simp [point,Direction.fromAxes]

theorem thin_connected (T : Finset Cell) (p : Cell) : Connected (thin T p) := by
  have body : square p 500 ⊆ thin T p := Finset.subset_union_left
  have conn := rectangle_connected ((base p).1-500,(base p).2-500) ((base p).1+500,(base p).2+500)
  have go (x : Cell) (hx : x∈thin T p) : Nonempty (Walk (thin T p) (base p) x) := by
    rcases (thin_spec ..).mp hx with h|⟨d,a,t,lo,hi,types,rfl⟩
    · exact (conn _ (root p) _ h).map (·.weaken body)
    · have ht := types.imp_right And.right
      obtain ⟨w⟩ := conn _ (root p) _ (base_line p d ht)
      have seg := rectangle_connected (0,t) (1000,t)
      let f : Cell → Cell := fun u => base p+d.fromAxes u
      have sub : (Finset.Icc (0,t) (1000,t)).image f ⊆ thin T p := by
        intro _ h; obtain ⟨⟨a,b⟩,ab,rfl⟩ := Finset.mem_image.mp h
        obtain ⟨⟨la,lb⟩,⟨ua,ub⟩⟩ := Finset.mem_Icc.mp ab
        obtain rfl : b=t := le_antisymm ub lb
        exact (thin_spec ..).mpr (.inr ⟨d,a,b,la,ua,types,rfl⟩)
      obtain ⟨v⟩ := seg (0,t) (Finset.mem_Icc.mpr ⟨le_rfl,⟨show (0:ℤ)≤1000 by decide,le_rfl⟩⟩) (a,t) (Finset.mem_Icc.mpr ⟨⟨lo,le_rfl⟩,⟨hi,le_rfl⟩⟩)
      exact ⟨(w.weaken body).append ((v.mapCells f (d.axes_adj (base p))).weaken sub)⟩
  intro x hx y hy
  obtain ⟨a⟩ := go x hx
  obtain ⟨b⟩ := go y hy
  exact ⟨a.reverse.append b⟩

theorem thin_bounds {T : Finset Cell} {p x : Cell} (h : x∈thin T p) :
    x∈square p 1000 ∧ (|x.1-(base p).1|≤500 ∨ |x.2-(base p).2|≤500) := by
  rw [square_spec]
  rcases (thin_spec ..).mp h with h|⟨d,a,t,lo,hi,ht,rfl⟩
  · obtain ⟨u,v⟩ := (square_spec ..).mp h; omega
  · rcases ht with rfl|⟨_,rfl⟩ <;> cases d <;> simp [point,Direction.fromAxes,abs_le] <;> omega

private theorem front {T : Finset Cell} {p x : Cell} (d : Direction) (h : x∈thin T p)
    (out : d.step p∉T) (far : 800<d.forwardCoord (x-base p)) : d.left.forwardCoord (x-base p)=400 := by
  rcases (thin_spec ..).mp h with h|⟨e,a,t,lo,hi,ht,rfl⟩
  · obtain ⟨u,v⟩ := (square_spec ..).mp h
    cases d <;> dsimp [Direction.forwardCoord] at * <;> simp only [abs_le] at * <;> omega
  · cases d <;> cases e <;> dsimp [point,Direction.left,Direction.fromAxes,Direction.forwardCoord] at * <;>
      rcases ht with rfl|⟨mem,rfl⟩ <;> first | contradiction | omega

private theorem same_near {p q x y : Cell} (hx : x∈square p 1000) (hy : y∈square q 1000)
    (near : gridDist x y≤100) (thinX : |x.1-(base p).1|≤500 ∨ |x.2-(base p).2|≤500) :
    p=q ∨ Adjacent p q := by
  obtain ⟨a,b⟩ := (square_spec ..).mp hx
  obtain ⟨c,d⟩ := (square_spec ..).mp hy
  rcases p with ⟨i,j⟩; rcases q with ⟨k,l⟩
  simp only [base,gridDist,max_le_iff,abs_le,Adjacent,Prod.mk.injEq] at *
  omega

/-- The thin fibres built for disjoint sets have a quantitative gap even
when the original cells share an edge or meet diagonally. -/
theorem clearance {T W : Finset Cell} (dis : Disjoint T W) {p q x y : Cell}
    (hp : p∈T) (hq : q∈W) (hx : x∈thin T p) (hy : y∈thin W q) : 100<gridDist x y := by
  by_contra! near
  obtain ⟨bx,slim⟩ := thin_bounds hx
  obtain ⟨by',_⟩ := thin_bounds hy
  rcases same_near bx by' near slim with rfl|edge
  · exact Finset.disjoint_left.mp dis hp hq
  obtain ⟨d,rfl⟩ := unit_direction edge
  have e := reverse_native d p
  have op := front d hx (fun h => Finset.disjoint_left.mp dis h hq)
  have oq := front d.opposite hy (fun h => Finset.disjoint_left.mp dis hp (e ▸ h))
  obtain ⟨a,b⟩ := (square_spec ..).mp bx
  obtain ⟨c,f⟩ := (square_spec ..).mp by'
  cases d <;> dsimp only [gridDist,base,Direction.step,Direction.left,Direction.opposite,Direction.forwardCoord,Prod.fst_sub,Prod.snd_sub] at * <;>
    simp only [max_le_iff,abs_le] at * <;> omega

theorem point_rotate (t p : Cell) (d : Direction) (a k : ℤ) :
    quarter (base t) (point p d a k)=point (quarter t p) d.left a k := by
  cases d <;> ext <;> dsimp [quarter,base,point,Direction.fromAxes,Direction.left] <;> omega

private theorem step_rotate (t p : Cell) (d : Direction) : quarter t (d.step p)=d.left.step (quarter t p) := by
  cases d <;> ext <;> dsimp [quarter,Direction.step,Direction.left] <;> omega

private theorem square_rotate (t p : Cell) (a : ℤ) :
    (square p a).image (quarter (base t))=square (quarter t p) a := by
  have hh (x : Cell) : quarter (base t) x∈square (quarter t p) a ↔ x∈square p a := by
    rw [square_spec,square_spec]; simp only [base,quarter,abs_le]; omega
  ext x
  constructor
  · rintro h; obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h; exact (hh z).mpr hz
  · intro h; refine Finset.mem_image.mpr ⟨unquarter (base t) x,(hh _).mp ?_,quarter_unquarter ..⟩
    simpa using h

theorem thin_rotate (t p : Cell) (T : Finset Cell) :
    (thin T p).image (quarter (base t))=thin (T.image (quarter t)) (quarter t p) := by
  have next (d : Direction) : d.left.step (quarter t p)∈T.image (quarter t) ↔ d.step p∈T := by
    rw [← step_rotate,Finset.mem_image]; exact ⟨fun ⟨a,ha,e⟩ => (quarter_injective t e) ▸ ha, fun h => ⟨_,h,rfl⟩⟩
  ext z
  constructor
  · intro h; obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
    rcases (thin_spec ..).mp hx with h|⟨d,a,b,lo,hi,ht,rfl⟩
    · exact (thin_spec ..).mpr (.inl (square_rotate t p 500 ▸ Finset.mem_image_of_mem _ h))
    · exact (thin_spec ..).mpr (.inr ⟨d.left,a,b,lo,hi,ht.imp_right (And.imp_left (next d).mpr),point_rotate ..⟩)
  · intro h
    rcases (thin_spec ..).mp h with h|⟨d,a,b,lo,hi,ht,rfl⟩
    · rw [← square_rotate] at h
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_image_of_mem _ ((thin_spec ..).mpr (.inl hx))
    · have eq : d.right.left=d := by cases d <;> rfl
      rw [← eq] at ht ⊢
      exact Finset.mem_image.mpr ⟨point p d.right a b,(thin_spec ..).mpr
        (.inr ⟨d.right,a,b,lo,hi,ht.imp_right (And.imp_left (next d.right).mp),rfl⟩),point_rotate ..⟩

theorem mono {T W : Finset Cell} (sub : T⊆W) (p : Cell) : thin T p⊆thin W p := by
  intro x h; rcases (thin_spec ..).mp h with h|⟨d,a,b,lo,hi,ht,rfl⟩
  · exact (thin_spec ..).mpr (.inl h)
  · exact (thin_spec ..).mpr (.inr ⟨d,a,b,lo,hi,ht.imp_right (And.imp_left (fun h => sub h)),rfl⟩)

private theorem bridge (p : Cell) (d : Direction) (t : ℤ) :
    d.step (point p d 1000 t)=point (d.step p) d.opposite 1000 (-t) := by
  cases d <;> ext <;> dsimp [point,base,Direction.fromAxes,Direction.step,Direction.opposite] <;> omega

private theorem point_full (p : Cell) (d : Direction) (t : ℤ) (h : |t|≤1000) : point p d 1000 t∈square p 1000 := by
  apply (square_spec ..).mpr; cases d <;> simp [point,Direction.fromAxes] <;> omega

private theorem point_thin (A : Finset Cell) (p : Cell) (d : Direction) (t : ℤ)
    (h : t=400 ∨ d.step p∈A ∧ t=0) : point p d 1000 t∈thin A p :=
  (thin_spec ..).mpr (.inr ⟨d,1000,t,by decide,le_rfl,h,rfl⟩)

def fiber (A B : Finset Cell) (p : Cell) : Finset Cell :=
  if p∈A then thin A p else if p∈B then thin B p else square p 1000

private theorem fiber_swap (A B : Finset Cell) (dis : Disjoint A B) (p : Cell) : fiber A B p=fiber B A p := by
  by_cases a : p∈A <;> by_cases b : p∈B <;> simp [fiber,a,b]
  exact (Finset.disjoint_left.mp dis a b).elim

theorem fiber_sub_full (A B : Finset Cell) (p : Cell) : fiber A B p⊆square p 1000 := by
  unfold fiber; split_ifs <;> intro x h <;> first | exact (thin_bounds h).1 | exact h

theorem center_fiber (A B : Finset Cell) (p : Cell) : base p∈fiber A B p := by
  unfold fiber; split_ifs <;> first | exact (thin_spec ..).mpr (.inl (root p)) | exact (square_spec ..).mpr (by simp)

theorem parents_of_edge {p q x y : Cell} (hx : x∈square p 1000) (hy : y∈square q 1000) (e : Adjacent x y) :
    p=q ∨ Adjacent p q := by
  obtain ⟨a,b⟩ := (square_spec ..).mp hx; obtain ⟨c,d⟩ := (square_spec ..).mp hy
  rcases p with ⟨i,j⟩; rcases q with ⟨k,l⟩
  rcases e with rfl|rfl|rfl|rfl <;> simp only [base,Prod.mk.injEq,Adjacent,abs_le] at * <;> omega

theorem fiber_connected (A B : Finset Cell) (p : Cell) : Connected (fiber A B p) := by
  unfold fiber; split_ifs <;> first | exact thin_connected _ p | exact rectangle_connected _ _

def replacement (A B : Finset Cell) : CellReplacement where
  fiber := fiber A B
  nonempty p := ⟨_,center_fiber A B p⟩
  connected := fiber_connected A B
  disjoint := by
    intro p q ne; apply Finset.disjoint_left.mpr; intro x hx hy; apply ne
    obtain ⟨a,b⟩ := (square_spec ..).mp (fiber_sub_full A B p hx)
    obtain ⟨c,d⟩ := (square_spec ..).mp (fiber_sub_full A B q hy)
    ext <;> simp only [base,abs_le] at * <;> omega
  adjacent := fun _ _ _ hx _ hy e => parents_of_edge (fiber_sub_full A B _ hx) (fiber_sub_full A B _ hy) e

private theorem fiber_right (A B : Finset Cell) (p : Cell) (d : Direction) : point p d 1000 400∈fiber A B p := by
  unfold fiber; split_ifs <;> first | exact point_thin _ p d _ (.inl rfl) | exact point_full _ _ _ (by decide)

private theorem contact_full {A B : Finset Cell} (p : Cell) (d : Direction)
    (outA : d.step p∉A) (outB : d.step p∉B) :
    ∃ x∈fiber A B p, ∃ y∈fiber A B (d.step p), Adjacent x y := by
  refine ⟨_,fiber_right A B p d,_,?_,direction_adj d _⟩
  rw [bridge]; simp only [fiber,ite_eq_right outA,ite_eq_right outB]
  exact point_full _ _ _ (by decide)

private theorem contact_same {A B : Finset Cell} (p : Cell) (d : Direction)
    (a : p∈A) (b : d.step p∈A) : ∃ x∈fiber A B p, ∃ y∈fiber A B (d.step p), Adjacent x y := by
  simp only [fiber,ite_eq_left a,ite_eq_left b]
  refine ⟨_,point_thin A p d 0 (.inr ⟨b,rfl⟩),_,?_,direction_adj d _⟩
  rw [bridge,neg_zero]; exact point_thin A _ _ 0 (.inr ⟨(by simpa only [reverse_native] using a),rfl⟩)

theorem contact {A B : Finset Cell} (dis : Disjoint A B) {p q : Cell} (e : Adjacent p q)
    (ab : ¬(p∈A ∧ q∈B)) (ba : ¬(p∈B ∧ q∈A)) : ∃ x∈fiber A B p, ∃ y∈fiber A B q, Adjacent x y := by
  obtain ⟨d,rfl⟩ := unit_direction e
  by_cases a : d.step p∈A
  · by_cases b : p∈A
    · exact contact_same p d b a
    · have pb := fun h => ba ⟨h,a⟩
      obtain ⟨x,hx,y,hy,edge⟩ := contact_full (A:=A) (B:=B) (d.step p) d.opposite
        (by simpa only [reverse_native] using b) (by simpa only [reverse_native] using pb)
      exact ⟨y,reverse_native d p ▸ hy,x,hx,adjacent_reverse edge⟩
  · by_cases b : d.step p∈B
    · by_cases pb : p∈B
      · rw [fiber_swap A B dis p,fiber_swap A B dis (d.step p)]; exact contact_same p d pb b
      · have pa := fun h => ab ⟨h,b⟩
        obtain ⟨x,hx,y,hy,edge⟩ := contact_full (A:=A) (B:=B) (d.step p) d.opposite
          (by simpa only [reverse_native] using pa) (by simpa only [reverse_native] using pb)
        exact ⟨y,reverse_native d p ▸ hy,x,hx,adjacent_reverse edge⟩
    · exact contact_full p d a b

private theorem fiber_rotate {A B : Finset Cell} {t p : Cell} (image : A.image (quarter t)=B)
    (pb : p∉B) (qa : quarter t p∉A) : (fiber A B p).image (quarter (base t))=fiber A B (quarter t p) := by
  have iff : quarter t p∈B ↔ p∈A := by
    rw [← image,Finset.mem_image]; exact ⟨fun ⟨a,ha,h⟩ => (quarter_injective t h) ▸ ha,fun hp => ⟨p,hp,rfl⟩⟩
  by_cases h : p∈A
  · simpa [fiber,h,qa,iff.mpr h,image] using thin_rotate t p A
  · simpa [fiber,h,pb,qa,iff.not.mpr h] using square_rotate t p 1000

def shape (A : Finset Cell) := A.biUnion (thin A)

private theorem shape_expand (A : Finset Cell) : (replacement A ∅).expand A=shape A := by
  ext z
  simp only [CellReplacement.expand,replacement,shape,Finset.mem_biUnion]
  apply exists_congr; intro p; apply and_congr_right; intro hp; simp [fiber,hp]

theorem shape_connected {A : Finset Cell} (conn : Connected A) : Connected (shape A) := by
  rw [← shape_expand]
  apply CellReplacement.expand_connected _ _ conn; intro p hp q hq e
  exact contact (Finset.disjoint_empty_right A) e (by simp) (by simp)

theorem shape_rotate (A : Finset Cell) (t : Cell) :
    (shape A).image (quarter (base t))=shape (A.image (quarter t)) := by
  ext y; constructor
  · intro h; obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨p,hp,xp⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_biUnion.mpr ⟨_,Finset.mem_image_of_mem _ hp,thin_rotate t p A ▸ Finset.mem_image_of_mem _ xp⟩
  · intro h; obtain ⟨q,hq,hx⟩ := Finset.mem_biUnion.mp h
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
    rw [← thin_rotate] at hx; obtain ⟨x,hx',rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image_of_mem _ (Finset.mem_biUnion.mpr ⟨p,hp,hx'⟩)

theorem shape_clear {A B : Finset Cell} (dis : Disjoint A B) {x y : Cell} (hx : x∈shape A) (hy : y∈shape B) :
    100<gridDist x y := by
  obtain ⟨p,hp,px⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨q,hq,qy⟩ := Finset.mem_biUnion.mp hy
  exact clearance dis hp hq px qy

end Template

variable {S : Finset Cell}

/-- An exposed cell of the original mixed component together with an empty
neighbour reaching infinity in a new board. -/
def OutsideWitness {T : Finset Cell} {u v : Split S} {a b : Split T}
    (f : RefinementMap u v a b) (L : Finset Cell) : Prop :=
  ∃ x∈a.first ∩ b.second, f.parent x∈L ∧ ∃ y, Adjacent x y ∧ ExteriorCell T y

/-- Data that must survive when transporting a point past the original
outside common core. The protected set contains the actual refined fibres. -/
structure ProtectedBoard (u v : Split S) where
  board : Finset Cell
  first : Split board
  second : Split board
  projection : RefinementMap u v first second
  component : Finset Cell
  region : Finset Cell
  component_ok : ComponentOf (u.first ∩ v.second) component
  exposed : OutsideWitness projection component
  contains : ∀ x∈board, projection.parent x∈core u v ∩ component → x∈region
  nonempty : region.Nonempty
  connected : Connected region
  symmetric : ∀ x∈region, paired first.shift second.shift x∈region
  gap : ∀ x∈region, ∀ y∈region.image (quarter first.shift), 100<gridDist x y
  occupied : ∃ x∈first.first, x∈region

private theorem exterior_replaced {T : Finset Cell} (f : CellReplacement)
    (contact : ∀ p∉T, ∀ q∉T, Adjacent p q → ∃ x∈f.fiber p, ∃ y∈f.fiber q, Adjacent x y)
    {p x : Cell} (outside : ExteriorCell T p) (hx : x∈f.fiber p) : ExteriorCell (f.expand T) x := by
  intro E
  obtain ⟨q,nq,B,dis,⟨w⟩⟩ := outside (E.image f.parent)
  obtain ⟨y,hy⟩ := f.nonempty q
  have no {a : Cell} (ha : a∈B) : a∉T := fun h => Finset.disjoint_left.mp dis ha h
  refine ⟨y,fun h => nq (Finset.mem_image.mpr ⟨y,h,f.parent_of hy⟩),f.expand B,?_,
    f.lift_walk B (fun a ha b hb => contact a (no ha) b (no hb)) w x hx y hy⟩
  exact Finset.disjoint_left.mpr (fun _ a b => Finset.disjoint_left.mp dis (f.fiber_of a).1 (f.fiber_of b).1)

/-- Any two distinct dissections admit an explicit refinement with a
positive gap around every possible original right or bottom extremum. -/
theorem protected_board_exists (u v : Split S) (diff : ¬SamePartition u v) : Nonempty (ProtectedBoard u v) := by
  have ne : u.shift≠v.shift := fun e => diff (.inl (uniqueness_same_center u v (congrArg twiceCenter e)))
  obtain ⟨m,M,L,U,supp,out,hU,_⟩ := distinct_splits_force_protected_region u v diff
  let I := symmetrize u v (core u v ∩ L)
  let J := I.image (quarter u.shift)
  let f := Template.replacement I J
  have coreI : I⊆core u v := by
    intro z hz; rcases Finset.mem_union.mp hz with a|a
    · exact (Finset.mem_inter.mp a).1
    · obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp a
      exact (paired_mem_core u v p).mpr (Finset.mem_inter.mp hp).1
  have inU : I⊆U := by
    intro z hz; rcases Finset.mem_union.mp hz with a|a
    · exact hU.contains a
    · obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp a
      exact hU.invariant ▸ Finset.mem_image_of_mem _ (hU.contains hp)
  have mixed {z : Cell} (h : z∈I) := ((mem_core u v z).mp (coreI h)).1
  have other {z : Cell} (h : z∈J) : z∈u.second ∧ z∈v.first := by
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp h; exact Finset.mem_inter.mp (quarter_core u v (coreI hp))
  have dis : Disjoint I J := Finset.disjoint_left.mpr (fun _ h k => Finset.disjoint_left.mp u.apart (mixed h).1 (other k).1)
  have rotU : f.RespectsRotation u (Template.base u.shift) := by
    intro p hp
    exact Template.fiber_rotate rfl (fun h => Finset.disjoint_left.mp u.apart hp (other h).1)
      (fun h => Finset.disjoint_left.mp u.apart (mixed h).1 (u.quarter_mem hp))
  have ji : J.image (quarter v.shift)=I := by
    change (I.image (quarter u.shift)).image (quarter v.shift)=I
    rw [Finset.image_image]; exact symmetrize_image u v _
  have rotV : f.RespectsRotation v (Template.base v.shift) := by
    intro p hp
    change (Template.fiber I J p).image _=Template.fiber I J _
    rw [Template.fiber_swap I J dis p,Template.fiber_swap I J dis (quarter v.shift p)]
    exact Template.fiber_rotate ji (fun h => Finset.disjoint_left.mp v.apart hp (mixed h).2)
      (fun h => Finset.disjoint_left.mp v.apart (other h).2 (v.quarter_mem hp))
  have cu : Connected (f.expand u.first) := by
    apply f.expand_connected _ u.connected_first; intro p hp q hq e
    exact Template.contact dis e (fun h => Finset.disjoint_left.mp u.apart hq (other h.2).1)
      (fun h => Finset.disjoint_left.mp u.apart hp (other h.1).1)
  have cv : Connected (f.expand v.first) := by
    apply f.expand_connected _ v.connected_first; intro p hp q hq e
    exact Template.contact dis e (fun h => Finset.disjoint_left.mp v.apart hp (mixed h.1).2)
      (fun h => Finset.disjoint_left.mp v.apart hq (mixed h.2).2)
  let a := f.split u _ rotU cu
  let b := f.split v _ rotV cv
  let proj := f.refinement u v _ _ rotU rotV cu cv
  let A := Template.shape U
  obtain ⟨p,hp,side⟩ := supp.right
  have pk := (support_sides u v ne supp hp).1 (.inl side)
  have pl := out.2 p (Finset.mem_inter.mpr ((mem_core u v p).mp pk).1) (.inr (.inl side))
  have pi : p∈I := Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨pk,pl⟩)
  have inRegion {z x : Cell} (hz : z∈I) (hx : x∈f.fiber z) : x∈A := by
    change x∈Template.fiber I J z at hx
    simp only [Template.fiber,ite_eq_left hz] at hx
    exact Finset.mem_biUnion.mpr ⟨z,inU hz,Template.mono inU z hx⟩
  have center : Template.base p∈f.fiber p := Template.center_fiber I J p
  refine ⟨⟨f.expand S,a,b,proj,L,A,out.1,?_,?_,⟨_,inRegion pi center⟩,Template.shape_connected hU.connected,?_,?_,?_⟩⟩
  · obtain ⟨q,edge,ext⟩ := (exposed_iff_exterior_neighbor u v ne supp p).mp (.inr (.inl side))
    have noI {w : Cell} (hw : w∉S) : w∉I := fun h => hw (u.of_first (mixed h).1)
    have noJ {w : Cell} (hw : w∉S) : w∉J := fun h => hw (u.of_second (other h).1)
    obtain ⟨x,hx,y,hy,xy⟩ := Template.contact dis edge
      (fun h => noJ (exterior_free ext) h.2) (fun h => noI (exterior_free ext) h.2)
    refine ⟨x,Finset.mem_inter.mpr ⟨f.fiber_sub (mixed pi).1 hx,f.fiber_sub (mixed pi).2 hx⟩,
      (by change f.parent x∈L; rw [f.parent_of (p:=p) hx]; exact pl),y,xy,exterior_replaced f ?_ ext hy⟩
    intro w nw z _ wz; exact Template.contact dis wz (fun h => noI nw h.1) (fun h => noJ nw h.1)
  · intro x hx h; have seed : proj.parent x∈I := Finset.mem_union_left _ h
    exact inRegion seed (f.fiber_of hx).2
  · intro x hx
    have sym : ((U.image (quarter u.shift)).image (quarter v.shift))=U := by rw [Finset.image_image]; exact hU.invariant
    have eq : (A.image (quarter a.shift)).image (quarter b.shift)=A := by
      change ((Template.shape U).image (quarter (Template.base u.shift))).image (quarter (Template.base v.shift))=Template.shape U
      rw [Template.shape_rotate,Template.shape_rotate,sym]
    exact eq ▸ Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hx)
  · intro x hx y hy
    change y∈(Template.shape U).image (quarter (Template.base u.shift)) at hy
    rw [Template.shape_rotate] at hy; exact Template.shape_clear hU.free hx hy
  · exact ⟨_,f.fiber_sub (mixed pi).1 center,inRegion pi center⟩
/-- The complete periodic family of copies, in native grid coordinates. -/
def orbitRegion (r s : Cell) (A : Finset Cell) (p : Cell) : Prop := ∃ j : Cell × Bool, p∈A.image (placed r s j)

private theorem period_formula (r s l : Cell) : periodVector r s l=
    (l.1*(s.1-r.1)-l.2*(s.2-r.2),l.1*(s.2-r.2)+l.2*(s.1-r.1)) := by
  ext <;> simp [periodVector,quarter]; ring

private theorem placed_zero (r s p : Cell) : placed r s (0,false) p=p := by simp [placed,periodVector]
private theorem placed_one (r s p : Cell) : placed r s (0,true) p=quarter r p := by simp [placed,periodVector]

private theorem orbit_shift (r s : Cell) (A : Finset Cell) (p : Cell) (n : ℤ) :
    orbitRegion r s A (p+n • (s-r)) ↔ orbitRegion r s A p := by
  have f (p : Cell) (n : ℤ) (h : orbitRegion r s A p) : orbitRegion r s A (p+n • (s-r)) := by
    obtain ⟨⟨l,b⟩,hx⟩ := h
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    refine ⟨((l.1+n,l.2),b),Finset.mem_image.mpr ⟨a,ha,?_⟩⟩
    cases b <;> ext <;> simp [placed,period_formula] <;> ring
  exact ⟨fun h => by simpa [add_assoc] using f _ (-n) h,f _ n⟩

private theorem orbit_turn (r s : Cell) (A : Finset Cell) (sym : ∀ p∈A, paired r s p∈A) :
    ∀ t, (t=r ∨ t=s) → ∀ x, orbitRegion r s A (quarter t x) ↔ orbitRegion r s A x := by
  have f (x : Cell) (h : orbitRegion r s A x) : orbitRegion r s A (quarter r x) := by
    obtain ⟨⟨l,b⟩,hx⟩ := h; obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    cases b
    · refine ⟨((-l.2,l.1),true),Finset.mem_image.mpr ⟨p,hp,?_⟩⟩
      ext <;> simp [placed,quarter,period_formula] <;> ring
    · refine ⟨((-l.2-1,l.1),false),Finset.mem_image.mpr ⟨paired r s p,sym p hp,?_⟩⟩
      ext <;> simp [placed,paired,quarter,period_formula] <;> ring
  intro t ht
  have g (x : Cell) : orbitRegion r s A x → orbitRegion r s A (quarter t x) := by
    intro hx; rcases ht with eq|eq <;> rw [eq]
    · exact f x hx
    · have e : quarter s x=quarter r x+(1:ℤ) • (s-r) := by ext <;> simp [quarter]; omega
      rw [e]; exact (orbit_shift r s A _ 1).mpr (f x hx)
  intro x; exact ⟨fun h => by simpa only [quarter_four] using g _ (g _ (g _ h)),g x⟩

private theorem placed_adj (r s : Cell) (j : Cell × Bool) (a b : Cell) (e : Adjacent a b) :
    Adjacent (placed r s j a) (placed r s j b) := by
  rcases j with ⟨l,k⟩; cases k
  · exact translate_adj _ a b e
  · exact translate_adj _ _ _ (quarter_adj r a b e)

private theorem placed_fill (r s : Cell) (j : Cell × Bool) (A : Finset Cell) :
    (filledCells A).image (placed r s j)=filledCells (A.image (placed r s j)) := by
  rcases j with ⟨l,k⟩; cases k
  · exact filled_translate .. 
  · have c (B : Finset Cell) : B.image (placed r s (l,true))=(B.image (quarter r)).image (·+periodVector r s l) := by
      rw [Finset.image_image]; rfl
    rw [c,c,fill_quarter,filled_translate]

private theorem path_leaves_copies {ι : Type*} (A : ι → Finset Cell)
    (apart : ∀ i j, i≠j → ∀ x∈A i, ∀ y∈A j, 1<gridDist x y)
    {S : Finset Cell} (conn : Connected S) {i j : ι} (ne : i≠j)
    {a b : Cell} (ha : a∈S) (hb : b∈S) (inA : a∈A i) (inB : b∈A j) :
    ∃ p∈S, ∀ t, p∉A t := by
  classical
  by_contra! allIn
  obtain ⟨w⟩ := conn a ha b hb
  have go {p : Cell} (v : Walk S a p) : p∈A i := by
    induction v with
    | nil => exact inA
    | @snoc x y _ xy hy ih =>
      obtain ⟨t,ty⟩ := allIn y hy
      by_cases eq : i=t
      · exact eq ▸ ty
      · exact ((apart i t eq x ih y ty).ne' (adj_distance_one xy)).elim
  have gap := apart i j ne b (go w) b inB
  rw [gridDist_self] at gap; omega

/-- If two different splits exist, some occupied cell belongs to the clear
corridor, and there are routes from it to arbitrarily distant period translates. -/
theorem ProtectedBoard.escape_routes {S : Finset Cell} {u v : Split S} (g : ProtectedBoard u v)
    (diff : ¬SamePartition u v) :
    let A := filledCells (halo g.region 10)
    ∃ p∈g.board, ∀ n : ℤ, GridRoute (fun z => ¬orbitRegion g.first.shift g.second.shift A z)
      p (p+n • (g.second.shift-g.first.shift)) := by
  let r := g.first.shift
  let s := g.second.shift
  let A := filledCells (halo g.region 10)
  let copies (j : Cell × Bool) := A.image (placed r s j)
  have conn := connected_of_different_partitions g.first g.second (g.projection.different diff)
  have ne : r≠s := fun e => g.projection.different diff (.inl (uniqueness_same_center _ _ (congrArg twiceCenter e)))
  have sep := buffered_physical_packing _ g.nonempty g.connected r s ne g.symmetric g.gap
  have apart (i j : Cell × Bool) (ne : i≠j) (x : Cell) (hx : x∈copies i) (y : Cell) (hy : y∈copies j) :
      1<gridDist x y := (show (1:ℤ)≤30 by decide).trans_lt (sep i j ne x hx y hy)
  obtain ⟨a,ha,hA⟩ := g.occupied
  have aA : a∈A := subset_filledCells _ (halo_sub _ (by decide) hA)
  have e₁ : a∈copies (0,false) := Finset.mem_image.mpr ⟨a,aA,placed_zero r s a⟩
  have e₂ : quarter r a∈copies (0,true) := Finset.mem_image.mpr ⟨a,aA,placed_one r s a⟩
  obtain ⟨p,hp,free⟩ := path_leaves_copies copies apart conn (i := (0,false)) (j := (0,true)) (by decide)
      (g.first.of_first ha) (g.first.of_second (g.first.quarter_mem ha)) e₁ e₂
  refine ⟨p,hp,?_⟩; intro n
  have qfree : ¬orbitRegion r s A (p+n • (s-r)) := fun h => (not_exists.mpr free) ((orbit_shift r s A p n).mp h)
  have cw (i : Cell × Bool) : Connected (copies i) :=
    connected_image (filledCells_connected _ (halo_connected _ g.connected (by decide))) _ (placed_adj r s i)
  have solid (i : Cell × Bool) (x : Cell) (h : x∉copies i) : ExteriorCell (copies i) x := by
    change x∉A.image _ at h; change ExteriorCell (A.image _) x
    dsimp only [A] at h ⊢; rw [placed_fill] at h ⊢; exact outside_filledCells h
  obtain ⟨F,hF,w⟩ := route_around_obstacles copies cw solid apart free (not_exists.mp qfree)
  exact ⟨F,fun z hz => not_exists.mpr (hF z hz),w⟩



/-- Uniform coordinate scaling, including the offsets of the rotations. -/
def scale (k : ℤ) (p : Cell) : Cell := (k*p.1,k*p.2)
def unscale (k : ℤ) (p : Cell) : Cell := (p.1/k,p.2/k)

private theorem unscale_scale {k : ℤ} (h : 0<k) (p : Cell) : unscale k (scale k p)=p := by
  ext <;> simp [unscale,scale,h.ne']

private theorem scale_comp (n k : ℤ) (p : Cell) : scale n (scale k p)=scale (n*k) p := by
  ext <;> simp [scale,mul_assoc]

private theorem scale_quarter (k : ℤ) (t p : Cell) : scale k (quarter t p)=quarter (scale k t) (scale k p) := by
  ext <;> simp [scale,quarter,mul_sub,mul_add]

private theorem scaled_gridDist {k : ℤ} (hk : 0≤k) (x y : Cell) :
    gridDist (scale k x) (scale k y)=k*gridDist x y := by
  simp only [gridDist,scale,← mul_sub,abs_mul,abs_of_nonneg hk,mul_max_of_nonneg _ _ hk]

private theorem rotate_iff_of_closed (P : Cell → Prop) (t : Cell) (f : ∀ x, P x → P (quarter t x)) (x : Cell) :
    P (quarter t x) ↔ P x := ⟨fun h => by simpa only [quarter_four] using f _ (f _ (f _ h)),f x⟩

namespace LocalMotions

noncomputable def enlarge (g : LocalMotions) (k : ℤ) (hk : 0<k) (rad : g.radius=11) : LocalMotions where
  sites := scale k '' g.sites
  direction x := g.direction (unscale k x)
  radius := (21*k)/2
  positive := by omega
  separated := by
    rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ ne
    have e : a≠b := fun h => ne (congrArg (scale k) h)
    have sep := g.separated a ha b hb e
    rw [rad] at sep
    rw [scaled_gridDist hk.le]
    have z := mul_le_mul_of_nonneg_left sep hk.le; omega

theorem enlarge_respects (g : LocalMotions) (k : ℤ) (hk : 0<k) (rad : g.radius=11) (t : Cell) (ht : g.Respects t) :
    (g.enlarge k hk rad).Respects (scale k t) := by
  let G := g.enlarge k hk rad
  constructor
  · apply rotate_iff_of_closed
    rintro _ ⟨a,ha,rfl⟩; exact ⟨_,(ht.1 a).mpr ha,scale_quarter ..⟩
  · rintro _ ⟨a,ha,rfl⟩; change g.direction (unscale k (quarter (scale k t) (scale k a)))=(g.direction (unscale k (scale k a))).left
    rw [← scale_quarter,unscale_scale hk,unscale_scale hk,ht.2 a ha]

end LocalMotions

/-- A one-step motion whose entire orbit has a fixed buffer around a given
finite set of protected positions. -/
def CanMove (r s : Cell) (P : Finset Cell) (z : Cell) (d : Direction) : Prop :=
  ∃ g : LocalMotions, g.radius=11 ∧ g.Respects r ∧ g.Respects s ∧ z∈g.sites ∧ g.direction z=d ∧
    ∀ a∈g.sites, ∀ b∈P, 12≤gridDist a b

private theorem unit_in_fiber (D : LatticeShift) (a : Cell) (d : Direction) : d.step (D.center a)∈D.cells a := by
  apply D.arm_in a d; apply (D.mem_arm ..).mpr
  have bound := (D.arm_bounds a d).1
  exact ⟨1,0,by decide,by omega,by decide,by decide,by cases d <;> ext <;> simp [Direction.step,Direction.fromAxes] <;> omega⟩

private theorem safe_fiber (D : LatticeShift) {a y : Cell} (hy : y∈D.replacement.fiber a) : gridDist y (D.center a)≤11 := by
  obtain ⟨x,y',_⟩ := D.cell_bounds hy; exact max_le x y'

private theorem enlarged_quiet (g : LocalMotions) (k : ℤ) (hk : 0<k) (rad : g.radius=11)
    (P : Finset Cell) (safe : ∀ a∈g.sites, ∀ b∈P, 12≤gridDist a b) {z p : Cell}
    (hp : p∈P) (near : gridDist z (scale k p)<k) : ¬(g.enlarge k hk rad).Active z := by
  rintro ⟨_,⟨a,ha,rfl⟩,h⟩
  change gridDist (scale k a) z<21*k/2 at h
  have d := gridDist_triangle (scale k a) z (scale k p)
  rw [scaled_gridDist hk.le] at d
  have lb := mul_le_mul_of_nonneg_left (safe a ha p hp) hk.le
  omega

private theorem enlarged_step (g : LocalMotions) (k : ℤ) (hk : 0<k) (odd : k%2=1) (rad : g.radius=11)
    (m : Cell) (d : Direction) (hs : m∈g.sites) (hd : g.direction m=d) :
    scale (21*k) (d.step m) ∈ (g.enlarge k hk rad).warp.replacement.fiber (scale k m) := by
  let G := g.enlarge k hk rad
  have site : scale k m∈G.sites := ⟨m,hs,rfl⟩
  have dir : G.direction (scale k m)=d := by change g.direction (unscale k (scale k m))=d; rw [unscale_scale hk,hd]
  have center := G.moved_center (scale k m) site
  rw [dir] at center
  have e : 2*G.radius+1=21*k := by change 2*(21*k/2)+1=21*k; omega
  have eq : d.step (G.warp.center (scale k m))=scale (21*k) (d.step m) := by
    rw [center]; cases d <;> ext <;> dsimp [scale,Direction.step,Direction.fromAxes] <;> ring_nf at * <;> omega
  rw [← eq]; exact unit_in_fiber G.warp _ d

variable {S : Finset Cell}

/-- The marked cell is at its prescribed position. Every descendant of
the original extreme component stays within one rescaled cell of the
fixed finite set, uniformly in the number of steps. -/
structure TransportState (u v : Split S) (L P : Finset Cell) (r s : Cell) (k : ℤ) (z : Cell) where
  board : Finset Cell
  first : Split board
  second : Split board
  projection : RefinementMap u v first second
  r_eq : first.shift=scale k r
  s_eq : second.shift=scale k s
  witness : ∃ x∈first.first ∩ second.second, projection.parent x∈L ∧ ∃ y, Adjacent x y ∧ ExteriorCell board y
  marked : scale k z∈board
  locked : ∀ x∈board, projection.parent x∈core u v ∩ L → ∃ b∈P, gridDist x (scale k b)<k

namespace TransportState
variable {u v : Split S} {L P : Finset Cell} {r s : Cell} {k : ℤ} {z : Cell}

theorem advance (T : TransportState u v L P r s k z) (hk : 0<k) (odd : k%2=1) (d : Direction)
    (ok : CanMove r s P z d) : Nonempty (TransportState u v L P r s (21*k) (d.step z)) := by
  obtain ⟨g,rad,gr,gs,site,dir,safe⟩ := ok
  let G := g.enlarge k hk rad
  let D := G.warp
  have h : D.Compatible T.first.shift := T.r_eq ▸ G.compatible _ (g.enlarge_respects k hk rad r gr)
  have j : D.Compatible T.second.shift := T.s_eq ▸ G.compatible _ (g.enlarge_respects k hk rad s gs)
  let a := D.split T.first h
  let b := D.split T.second j
  let f := T.projection.comp (D.refinement T.first T.second h j)
  have shifts (t : Cell) : LatticeShift.scaledShift (scale k t)=scale (21*k) t := scale_comp 21 k t
  refine ⟨⟨D.replacement.expand T.board,a,b,f,?_,?_,?_,?_,?_⟩⟩
  · change LatticeShift.scaledShift T.first.shift=_; rw [T.r_eq,shifts]
  · change LatticeShift.scaledShift T.second.shift=_; rw [T.s_eq,shifts]
  · obtain ⟨p,hp,pl,ext⟩ := T.witness
    obtain ⟨x,hx,y,edge,ey⟩ := D.replacement.exposed_fiber (fun _ _ => D.cells_touch) ext
    refine ⟨x,Finset.mem_inter.mpr
      ⟨D.replacement.fiber_sub (Finset.mem_inter.mp hp).1 hx,D.replacement.fiber_sub (Finset.mem_inter.mp hp).2 hx⟩,
      ?_,y,edge,ey⟩
    change T.projection.parent (D.replacement.parent x)∈L; rwa [D.replacement.parent_of hx]
  · exact D.replacement.fiber_sub T.marked (enlarged_step g k hk odd rad z d site dir)
  · intro y hy lock
    obtain ⟨mem,inc⟩ := D.replacement.fiber_of hy
    obtain ⟨p,hp,near⟩ := T.locked _ mem lock
    have quiet := enlarged_quiet g k hk rad P safe hp near
    have fixed : D.center (D.replacement.parent y)=scale 21 (D.replacement.parent y) := G.fixed_center _ quiet
    have child := safe_fiber D inc
    rw [fixed] at child
    have tri := gridDist_triangle y (scale 21 (D.replacement.parent y)) (scale 21 (scale k p))
    rw [scaled_gridDist (show (0:ℤ)≤21 by decide),scale_comp] at tri
    exact ⟨p,hp,by omega⟩

/-- Any finite permitted route can be followed while preserving the same
bound on every descendant of the original extreme component. -/
theorem follow (Pgood : Cell → Prop) (move : ∀ p, Pgood p → ∀ d, CanMove r s P p d)
    {a b : Cell} (route : GridRoute Pgood a b) (T : TransportState u v L P r s 1 a) :
    ∃ k : ℤ, 0<k ∧ k%2=1 ∧ Nonempty (TransportState u v L P r s k b) := by
  obtain ⟨F,good,⟨w⟩⟩ := route
  induction w with
  | nil => exact ⟨1,by decide,by decide,⟨T⟩⟩
  | @snoc p q w pq _ ih =>
    obtain ⟨k,hk,odd,⟨U⟩⟩ := ih
    obtain ⟨d,rfl⟩ := unit_direction pq
    exact ⟨21*k,by omega,by omega,U.advance hk odd d (move p (good _ w.end_mem) d)⟩

private theorem axis_scaled (k : ℤ) (r s p : Cell) : axisX (scale k r) (scale k s) (scale k p)=k^2*axisX r s p := by
  simp [axisX,twiceCenter,scale]; ring

private theorem axis_near (hk : 0<k) {p q : Cell} (dist : gridDist q (scale k p)<k) :
    axisX (scale k r) (scale k s) q ≤ k^2*(axisX r s p+2*(|s.1-r.1|+|s.2-r.2|)) := by
  have ds := max_lt_iff.mp dist
  have bound (x y : ℤ) (hx : |x|<k) : x*y≤k*|y| := by
    calc
      x*y ≤ |x*y| := le_abs_self _
      _ ≤ k*|y| := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hx.le (abs_nonneg _)
  have a := bound (q.1-k*p.1) (s.1-r.1) ds.1
  have b := bound (q.2-k*p.2) (s.2-r.2) ds.2
  have c := mul_le_mul_of_nonneg_left (add_le_add a b) (show 0≤2*k by omega)
  dsimp [axisX,scale,twiceCenter]; nlinarith only [c]

/-- A fixed, finite upper bound on every marked position that could be
reached in any of the rescaled boards. -/
theorem bound (diff : ¬SamePartition u v) (comp : ComponentOf (u.first ∩ v.second) L) :
    ∃ B : ℤ, ∀ (k : ℤ) (_ : 0<k) (z : Cell), TransportState u v L P r s k z → axisX r s z≤B := by
  let F := insert 0 (P.image (axisX r s))
  have non : F.Nonempty := ⟨_,Finset.mem_insert_self ..⟩
  refine ⟨F.max' non+2*(|s.1-r.1|+|s.2-r.2|),?_⟩
  intro k hk z T
  obtain ⟨q,hq,locked,edge⟩ := T.projection.no_escape diff comp T.witness _ T.marked
  obtain ⟨p,hp,close⟩ := T.locked q hq locked
  rw [T.r_eq,T.s_eq,axis_scaled] at edge
  have le := edge.trans (axis_near hk close)
  have positive : 0<k^2 := sq_pos_of_pos hk
  have base := (mul_le_mul_iff_right₀ positive).mp le
  have lim := F.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem (axisX r s) hp))
  omega

end TransportState



private def turnDirection (o d : Direction) : Direction :=
  match o with
  | .east => d | .north => d.left | .west => d.opposite | .south => d.right

private theorem turn_left (o d : Direction) : turnDirection o.left d=(turnDirection o d).left := by
  cases o <;> cases d <;> rfl

private inductive OrbitNode (r s a : Cell) : Cell → Direction → Prop
  | start : OrbitNode r s a a .east
  | first {x o} : OrbitNode r s a x o → OrbitNode r s a (quarter r x) o.left
  | second {x o} : OrbitNode r s a x o → OrbitNode r s a (quarter s x) o.left

private theorem orbit_affine (r s a : Cell) {p o} (h : OrbitNode (Template.base r) (Template.base s) a p o) :
    ∃ c : Cell, p=Template.base c+o.fromAxes a := by
  have rot (t c : Cell) (o : Direction) :
      quarter (Template.base t) (Template.base c+o.fromAxes a)=Template.base (quarter t c)+o.left.fromAxes a := by
    cases o <;> ext <;> dsimp [Template.base,quarter,Direction.fromAxes,Direction.left] <;> omega
  induction h with
  | start => exact ⟨0,by ext <;> simp [Template.base,Direction.fromAxes]⟩
  | first _ ih => obtain ⟨c,e⟩ := ih; rw [e,rot]; exact ⟨_,rfl⟩
  | second _ ih => obtain ⟨c,e⟩ := ih; rw [e,rot]; exact ⟨_,rfl⟩

def OnLane (a : Cell) : Prop := (∃ m : ℤ, a.1=2001*m+400) ∨ (∃ n : ℤ, a.2=2001*n+400)

set_option maxHeartbeats 2000000 in
private theorem orbit_separated (a : Cell) (lane : OnLane a) (c b : Cell) (d e : Direction)
    (h : gridDist (Template.base c+d.fromAxes a) (Template.base b+e.fromAxes a)<22) : d=e ∧ c=b := by
  rcases a with ⟨x,y⟩; rcases c with ⟨u,v⟩; rcases b with ⟨p,q⟩
  rcases lane with ⟨m,hx⟩|⟨m,hy⟩
  · change x=2001*m+400 at hx; subst x
    cases d <;> cases e <;> simp only [gridDist,Template.base,Direction.fromAxes,Prod.fst_add,Prod.snd_add,max_lt_iff,abs_lt,Prod.mk.injEq,true_and] at * <;> omega
  · change y=2001*m+400 at hy; subst y
    cases d <;> cases e <;> simp only [gridDist,Template.base,Direction.fromAxes,Prod.fst_add,Prod.snd_add,max_lt_iff,abs_lt,Prod.mk.injEq,true_and] at * <;> omega

private theorem filledHalo_symmetric (A : Finset Cell) (n : ℤ) (r s : Cell) (h : ∀ p∈A, paired r s p∈A) :
    ∀ p∈filledCells (halo A n), paired r s p∈filledCells (halo A n) := by
  have a : (A.image (quarter r)).image (quarter s)=A := by
    rw [Finset.image_image]; change A.image (paired r s)=A
    ext x; constructor
    · intro e; obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp e; exact h p hp
    · intro hx; exact Finset.mem_image.mpr ⟨_,h x hx,paired_twice ..⟩
  have b : ((filledCells (halo A n)).image (quarter r)).image (quarter s)=filledCells (halo A n) := by
    rw [fill_quarter,fill_quarter,halo_quarter,halo_quarter,a]
  intro p hp; exact b ▸ Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hp)

def clearLane (r s : Cell) (A : Finset Cell) (a : Cell) : Prop :=
  OnLane a ∧ ∃ q, ¬orbitRegion r s (filledCells (halo A 10)) q ∧ gridDist a (Template.base q)≤3000

private theorem node_safe (r s a : Cell) (A : Finset Cell) (sym : ∀ p∈A, paired r s p∈A)
    (lane : clearLane r s A a) {z o} (node : OrbitNode (Template.base r) (Template.base s) a z o) :
    ∃ q, ¬orbitRegion r s (filledCells (halo A 10)) q ∧ gridDist z (Template.base q)≤3000 := by
  let A' := filledCells (halo A 10)
  have step (t : Cell) (ht : t=r ∨ t=s) (z q : Cell) (free : ¬orbitRegion r s A' q)
      (near : gridDist z (Template.base q)≤3000) :
      ¬orbitRegion r s A' (quarter t q) ∧ gridDist (quarter (Template.base t) z) (Template.base (quarter t q))≤3000 := by
    refine ⟨(orbit_turn r s A' (filledHalo_symmetric A 10 r s sym) t ht q).not.mpr free,?_⟩
    change gridDist (quarter (scale 2001 t) z) (scale 2001 (quarter t q))≤3000
    rw [scale_quarter,gridDist_quarter]; exact near
  induction node with
  | start => exact lane.2
  | first _ ih => obtain ⟨q,hq,near⟩ := ih; exact ⟨_,step r (.inl rfl) _ q hq near⟩
  | second _ ih => obtain ⟨q,hq,near⟩ := ih; exact ⟨_,step s (.inr rfl) _ q hq near⟩

def enlargedSet (A : Finset Cell) := (Template.replacement ∅ ∅).expand A

/-- In the extra full-square subdivision, the offset lines avoid every
rotation centre, even while they turn corners. All orbit points can
therefore be displaced independently with the correct rotated directions. -/
theorem canMove_along_lane (r s : Cell) (A : Finset Cell) (sym : ∀ p∈A, paired r s p∈A)
    (m : Cell) (lane : clearLane r s A m) (d : Direction) :
    CanMove (Template.base r) (Template.base s) (enlargedSet A) m d := by
  classical
  let r' := Template.base r
  let s' := Template.base s
  let nodes (x : Cell) (o : Direction) := OrbitNode r' s' m x o
  let sites := {x : Cell | ∃ o, nodes x o}
  let direction (x : Cell) := if h : x∈sites then turnDirection (Classical.choose h) d else d
  have align {x y : Cell} {i j : Direction} (hx : nodes x i) (hy : nodes y j) (dist : gridDist x y<22) : i=j ∧ x=y := by
    obtain ⟨a,ex⟩ := orbit_affine r s m hx
    obtain ⟨b,ey⟩ := orbit_affine r s m hy
    rw [ex,ey] at dist
    obtain ⟨eq,ab⟩ := orbit_separated m lane.1 a b i j dist
    exact ⟨eq,by rw [ex,ey,ab,eq]⟩
  have val {x : Cell} {i : Direction} (hx : nodes x i) : direction x=turnDirection i d := by
    have h : x∈sites := ⟨i,hx⟩
    simp only [direction,dite_eq_left h]
    rw [(align (Classical.choose_spec h) hx (by rw [gridDist_self]; decide)).1]
  let g : LocalMotions := {
    sites := sites
    direction := direction
    radius := 11
    positive := by decide
    separated := by
      rintro x ⟨i,hi⟩ y ⟨j,hj⟩ ne
      by_contra! ds; exact ne (align hi hj ds).2 }
  have respects (t : Cell) (forward : ∀ x o, nodes x o → nodes (quarter t x) o.left) : g.Respects t := by
    constructor
    · apply rotate_iff_of_closed; rintro x ⟨o,h⟩; exact ⟨o.left,forward x o h⟩
    · rintro x ⟨o,h⟩
      change direction (quarter t x)=(direction x).left
      rw [val (forward x o h),val h,turn_left]
  have originNode : nodes m .east := .start
  refine ⟨g,rfl,respects r' (fun _ _ h => .first h),respects s' (fun _ _ h => .second h),⟨_,originNode⟩,val originNode,?_⟩
  rintro z ⟨o,hz⟩ p hp
  obtain ⟨q,free,near⟩ := node_safe r s m A sym lane hz
  obtain ⟨b,hb,inc⟩ := Finset.mem_biUnion.mp hp
  have bound := (Template.square_spec b p 1000).mp (Template.fiber_sub_full ∅ ∅ b inc)
  have within : gridDist p (Template.base b)≤1000 := max_le bound.1 bound.2
  have far : 10<gridDist q b := by
    by_contra! low; apply free
    refine ⟨(0,false),Finset.mem_image.mpr ⟨q,subset_filledCells _ ((mem_halo ..).mpr ⟨b,hb,?_⟩),placed_zero ..⟩⟩
    rwa [gridDist_symm]
  have sep : gridDist (Template.base q) (Template.base b)=2001*gridDist q b := scaled_gridDist (by decide) q b
  have x := gridDist_triangle (Template.base q) z (Template.base b)
  have y := gridDist_triangle z p (Template.base b)
  rw [gridDist_symm (Template.base q) z] at x
  omega

private def waypoint (p : Cell) : Cell := Template.base p + (400,400)

private theorem native_waypoints (r s : Cell) (A : Finset Cell) {p q : Cell}
    (route : GridRoute (fun x => ¬orbitRegion r s (filledCells (halo A 10)) x) p q) :
    GridRoute (clearLane r s A) (waypoint p) (waypoint q) := by
  obtain ⟨F,safe,⟨w⟩⟩ := route
  have base (p : Cell) (hp : p∈F) : clearLane r s A (waypoint p) := by
    refine ⟨.inl ⟨p.1,rfl⟩,p,safe p hp,?_⟩
    simp [waypoint,gridDist]
  have edge (p : Cell) (hp : p∈F) (d : Direction) :
      GridRoute (clearLane r s A) (waypoint p) (waypoint (d.step p)) := by
    let a := waypoint p
    let b := waypoint (d.step p)
    let l : Cell := (min a.1 b.1,min a.2 b.2)
    let u : Cell := (max a.1 b.1,max a.2 b.2)
    have ha : a∈Finset.Icc l u := Finset.mem_Icc.mpr ⟨⟨min_le_left ..,min_le_left ..⟩,⟨le_max_left ..,le_max_left ..⟩⟩
    have hb : b∈Finset.Icc l u := Finset.mem_Icc.mpr ⟨⟨min_le_right ..,min_le_right ..⟩,⟨le_max_right ..,le_max_right ..⟩⟩
    refine ⟨Finset.Icc l u,?_,rectangle_connected _ _ a ha b hb⟩
    intro x hx
    obtain ⟨⟨lx,ly⟩,⟨ux,uy⟩⟩ := Finset.mem_Icc.mp hx
    constructor
    · cases d <;> dsimp [l,u,a,b,waypoint,Template.base,Direction.step] at * <;>
        first | (left; exact ⟨p.1,by omega⟩) | (right; exact ⟨p.2,by omega⟩)
    · refine ⟨p,safe p hp,?_⟩
      cases d <;> dsimp [l,u,a,b,waypoint,Template.base,Direction.step,gridDist] at * <;>
        simp only [max_le_iff,abs_le] <;> omega
  induction w with
  | nil hp => exact GridRoute.refl (base _ hp)
  | snoc w e _ ih =>
    obtain ⟨d,rfl⟩ := unit_direction e
    exact ih.trans (edge _ w.end_mem d)


private theorem start_transport {S : Finset Cell} {u v : Split S} (g : ProtectedBoard u v) (p : Cell) (hp : p∈g.board) :
    Nonempty (TransportState u v g.component (enlargedSet g.region)
      (Template.base g.first.shift) (Template.base g.second.shift) 1 (waypoint p)) := by
  let f := Template.replacement ∅ ∅
  have touch (a b : Cell) (e : Adjacent a b) : ∃ x∈f.fiber a, ∃ y∈f.fiber b, Adjacent x y :=
    Template.contact (Finset.disjoint_empty_left ∅) e (by simp) (by simp)
  have rot {T : Finset Cell} (b : Split T) : f.RespectsRotation b (Template.base b.shift) := by
    intro p _; simpa [f,Template.replacement,Template.fiber] using Template.square_rotate b.shift p 1000
  have connected {T : Finset Cell} (b : Split T) : Connected (f.expand b.first) :=
    f.expand_connected _ b.connected_first (fun a _ c _ e => touch a c e)
  let a := f.split g.first _ (rot g.first) (connected g.first)
  let b := f.split g.second _ (rot g.second) (connected g.second)
  let proj := g.projection.comp (f.refinement g.first g.second _ _ (rot g.first) (rot g.second) (connected g.first) (connected g.second))
  have one (x : Cell) : scale 1 x=x := by ext <;> simp [scale]
  refine ⟨⟨f.expand g.board,a,b,proj,(one _).symm,(one _).symm,?_,?_,?_⟩⟩
  · obtain ⟨z,hz,old,ext⟩ := g.exposed
    obtain ⟨x,hx,y,xy,ey⟩ := f.exposed_fiber touch ext
    refine ⟨x,Finset.mem_inter.mpr ⟨f.fiber_sub (Finset.mem_inter.mp hz).1 hx,f.fiber_sub (Finset.mem_inter.mp hz).2 hx⟩,?_,y,xy,ey⟩
    change g.projection.parent (f.parent x)∈g.component; rwa [f.parent_of hx]
  · rw [one]; apply f.fiber_sub hp
    change waypoint p∈Template.fiber ∅ ∅ p
    simp only [Template.fiber,Finset.notMem_empty,ite_false,Template.square_spec,waypoint]
    simp
  · intro x hx locked
    have xg := f.fiber_of hx
    have old := g.contains _ xg.1 locked
    exact ⟨x,f.fiber_sub old xg.2,by rw [one,gridDist_self]; decide⟩

private theorem waypoint_axis (r s p : Cell) (n : ℤ) :
    axisX (Template.base r) (Template.base s) (waypoint (p+n • (s-r)))=
      axisX (Template.base r) (Template.base s) (waypoint p)+n*(2001^2*separation r s) := by
  simp [waypoint,Template.base,axisX,twiceCenter,separation]; ring

/-- On any finite square-grid board, two edge-connected, nonempty
quarter-turn dissections coincide up to exchange of their pieces.
The rotation centres and the number of holes are unrestricted. -/
theorem uniqueness : Uniqueness := by
  intro S u v
  by_contra diff
  obtain ⟨g⟩ := protected_board_exists u v diff
  let r := g.first.shift
  let s := g.second.shift
  let P := enlargedSet g.region
  obtain ⟨p,hp,routes⟩ := g.escape_routes diff
  let ax := axisX (Template.base r) (Template.base s) (waypoint p)
  obtain ⟨B,limit⟩ := TransportState.bound (P:=P) (r:=Template.base r) (s:=Template.base s) diff g.component_ok
  let n := max 0 (B-ax)+1
  have positive : 0<n := by dsimp [n]; omega
  have ne : r≠s := fun e => g.projection.different diff (.inl (uniqueness_same_center _ _ (congrArg twiceCenter e)))
  have inc : 1≤2001^2*separation r s := by have h := separation_pos ne; omega
  have growth : n≤n*(2001^2*separation r s) := by simpa using mul_le_mul_of_nonneg_left inc positive.le
  obtain ⟨start⟩ := start_transport g p hp
  let dest := p+n • (s-r)
  have route : GridRoute (clearLane r s g.region) (waypoint p) (waypoint dest) := native_waypoints r s g.region (routes n)
  obtain ⟨k,hk,_,⟨finish⟩⟩ := TransportState.follow (clearLane r s g.region)
    (fun a ha d => canMove_along_lane r s g.region g.symmetric a ha d) route start
  have below := limit k hk _ finish
  change axisX (Template.base r) (Template.base s) (waypoint (p+n • (s-r)))≤B at below
  rw [waypoint_axis] at below
  change ax+n*(2001^2*separation r s)≤B at below
  dsimp only [n] at growth below
  omega


/-- The same theorem with the rotation centres quantified over the whole
real plane. Each pair of pieces is ordered so the turn is counterclockwise. -/
theorem geometric_uniqueness (A B C D : Finset Cell) (c d : ℂ)
    (board : A∪B=C∪D) (disAB : Disjoint A B) (disCD : Disjoint C D)
    (ha : A.Nonempty) (hc : C.Nonempty) (ca : Connected A) (cc : Connected C)
    (ab : (fun x => geometricQuarter c (coordinate x)) '' (A : Set Cell)=coordinate '' (B : Set Cell))
    (cd : (fun x => geometricQuarter d (coordinate x)) '' (C : Set Cell)=coordinate '' (D : Set Cell)) :
    (A=C ∧ B=D) ∨ (A=D ∧ B=C) := by
  obtain ⟨r,hr⟩ := (geometric_image_iff_offset A B ha).mp ⟨c,ab⟩
  obtain ⟨s,hs⟩ := (geometric_image_iff_offset C D hc).mp ⟨d,cd⟩
  let u : Split (A∪B) := ⟨A,B,r,ha,hr ▸ ha.image _,ca,hr ▸ connected_image ca _ (quarter_adj r),disAB,rfl,hr⟩
  let v : Split (A∪B) := ⟨C,D,s,hc,hs ▸ hc.image _,cc,hs ▸ connected_image cc _ (quarter_adj s),disCD,board.symm,hs⟩
  exact uniqueness _ u v


/-! ## The unlabelled problem for closed unit squares in the plane -/

open Complex

private def inUnitSquare (z : ℂ) : Prop := |z.re|≤1/2 ∧ |z.im|≤1/2
private def squaresAt (A : Finset Cell) (pos : Cell → ℂ) : Set ℂ := {z | ∃ p∈A, inUnitSquare (z-pos p)}

/-- The geometric piece, including the boundary of every closed unit cell. -/
def footprint (A : Finset Cell) : Set ℂ := {z | ∃ p∈A, |z.re-(p.1:ℝ)|≤1/2 ∧ |z.im-(p.2:ℝ)|≤1/2}

private theorem footprint_eq (A : Finset Cell) : footprint A=squaresAt A coordinate := by
  ext z; simp [footprint,squaresAt,inUnitSquare,coordinate]

private theorem centers_in_footprint (A : Finset Cell) (p : Cell) : coordinate p∈footprint A ↔ p∈A := by
  have snap (a b : ℤ) (h : |(a:ℝ)-b|≤1/2) : a=b := by
    have z : |a-b|<(1:ℤ) := by exact_mod_cast (show |(a:ℝ)-b|<1 by linarith)
    rw [abs_lt] at z; omega
  change (∃ b∈A, _ ∧ _) ↔ _
  constructor
  · rintro ⟨b,hb,x,y⟩
    have a := snap p.1 b.1 (by simpa [coordinate] using x)
    have c := snap p.2 b.2 (by simpa [coordinate] using y)
    exact (Prod.ext a c) ▸ hb
  · intro hp; exact ⟨p,hp,by simp [coordinate],by simp [coordinate]⟩

private theorem rotate_squares (c : ℂ) (A : Finset Cell) :
    geometricQuarter c '' footprint A=squaresAt A (fun p => geometricQuarter c (coordinate p)) := by
  have eq (z y : ℂ) : inUnitSquare (geometricQuarter c z-geometricQuarter c y) ↔ inUnitSquare (z-y) := by
    rw [show geometricQuarter c z-geometricQuarter c y=I*(z-y) by unfold geometricQuarter; ring]
    simp [inUnitSquare,mul_re,mul_im,and_comm,abs_sub_comm]
  rw [footprint_eq]
  ext z; constructor
  · rintro ⟨y,⟨p,hp,h⟩,rfl⟩; exact ⟨p,hp,(eq ..).mpr h⟩
  · rintro ⟨p,hp,h⟩
    let y := c-I*(z-c)
    have inv : geometricQuarter c y=z := by
      unfold geometricQuarter y; rw [sub_sub_cancel_left,mul_neg,← mul_assoc,I_mul_I]; ring
    refine ⟨y,⟨p,hp,(eq ..).mp ?_⟩,inv⟩; rwa [inv]

private theorem same_support_coordinate (A B : Finset Cell) (f g : Cell → ℂ) (ha : A.Nonempty) (hb : B.Nonempty)
    (same : squaresAt A f=squaresAt B g) (coord : ℂ → ℝ) (axis : coord=Complex.re ∨ coord=Complex.im) :
    ∃ a∈A, ∃ b∈B, coord (f a)=coord (g b) := by
  have upper (A B : Finset Cell) (f g : Cell → ℂ) (sub : squaresAt A f⊆squaresAt B g)
      {a b : Cell} (ha : a∈A) (hb : ∀ x∈B, coord (g x)≤coord (g b)) : coord (f a)≤coord (g b) := by
    let corner := f a+(1/2:ℂ)+(1/2:ℂ)*I
    have inA : corner∈squaresAt A f := by
      refine ⟨a,ha,?_⟩
      simp [corner,inUnitSquare,mul_re,mul_im]
    obtain ⟨p,hp,h⟩ := sub inA
    have lim := hb p hp
    rcases axis with eq|eq <;> rw [eq] at lim ⊢ <;> dsimp [inUnitSquare] at h <;>
      simp only [corner,add_re,add_im,mul_re,mul_im,I_re,I_im] at h <;> norm_num [abs_le] at h <;> linarith
  obtain ⟨a,aa,ma⟩ := A.exists_max_image (fun p => coord (f p)) ha
  obtain ⟨b,bb,mb⟩ := B.exists_max_image (fun p => coord (g p)) hb
  exact ⟨a,aa,b,bb,le_antisymm (upper A B f g same.le aa mb) (upper B A g f same.ge bb ma)⟩

/-- Equality of the rotated *closed pieces*, as subsets of the Euclidean
plane, already forces an integer grid offset and equality of all cell centres. -/
theorem offset_of_footprints (A B : Finset Cell) (ha : A.Nonempty) (hb : B.Nonempty) (c : ℂ)
    (ab : geometricQuarter c '' footprint A=footprint B) : ∃ r : Cell, A.image (quarter r)=B := by
  have e : squaresAt A (fun p => geometricQuarter c (coordinate p))=squaresAt B coordinate := by
    rw [← rotate_squares,ab,← footprint_eq]
  obtain ⟨a,_,b,_,x⟩ := same_support_coordinate A B _ _ ha hb e Complex.re (.inl rfl)
  obtain ⟨p,_,q,_,y⟩ := same_support_coordinate A B _ _ ha hb e Complex.im (.inr rfl)
  let t : Cell := (b.1+a.2,q.2-p.1)
  have move (z : Cell) : geometricQuarter c (coordinate z)=coordinate (quarter t z) := by
    apply Complex.ext <;> simp [t,geometricQuarter,quarter,coordinate,mul_re,mul_im] at x y ⊢ <;> linarith
  refine ⟨t,?_⟩
  have realShape : footprint (A.image (quarter t))=footprint B := by
    rw [footprint_eq,footprint_eq,← e]
    ext z; constructor
    · rintro ⟨b,bA,h⟩; obtain ⟨p,pA,rfl⟩ := Finset.mem_image.mp bA
      exact ⟨p,pA,by change inUnitSquare (z-geometricQuarter c (coordinate p)); rwa [move]⟩
    · rintro ⟨p,pa,h⟩
      exact ⟨_,Finset.mem_image_of_mem _ pa,by rwa [← move]⟩
  ext z; rw [← centers_in_footprint,realShape,centers_in_footprint]

/-- Either piece may be rotated counterclockwise onto the other one. -/
def QuarterMatches (A B : Finset Cell) : Prop :=
  (∃ c : ℂ, geometricQuarter c '' footprint A=footprint B) ∨
  (∃ c : ℂ, geometricQuarter c '' footprint B=footprint A)

/-- Unordered uniqueness stated directly for equality of plane figures,
allowing both orders of the pieces and arbitrary real rotation centres. -/
theorem polyomino_uniqueness (A B C D : Finset Cell) (board : A∪B=C∪D)
    (ha : A.Nonempty) (hb : B.Nonempty) (hc : C.Nonempty) (hd : D.Nonempty)
    (ca : Connected A) (cb : Connected B) (cc : Connected C) (cd : Connected D)
    (ab : Disjoint A B) (de : Disjoint C D) (rotAB : QuarterMatches A B) (rotCD : QuarterMatches C D) :
    (A=C ∧ B=D) ∨ (A=D ∧ B=C) := by
  have order (S A B : Finset Cell) (cover : A∪B=S) (a : A.Nonempty) (b : B.Nonempty)
      (ca : Connected A) (cb : Connected B) (dis : Disjoint A B) (rot : QuarterMatches A B) :
      ∃ u : Split S, (u.first=A ∧ u.second=B) ∨ (u.first=B ∧ u.second=A) := by
    rcases rot with ⟨c,h⟩|⟨c,h⟩
    · obtain ⟨t,e⟩ := offset_of_footprints A B a b c h
      exact ⟨⟨A,B,t,a,b,ca,cb,dis,cover,e⟩,.inl ⟨rfl,rfl⟩⟩
    · obtain ⟨t,e⟩ := offset_of_footprints B A b a c h
      exact ⟨⟨B,A,t,b,a,cb,ca,dis.symm,(Finset.union_comm ..).trans cover,e⟩,.inr ⟨rfl,rfl⟩⟩
  obtain ⟨u,hu⟩ := order _ A B rfl ha hb ca cb ab rotAB
  obtain ⟨v,hv⟩ := order (A∪B) C D board.symm hc hd cc cd de rotCD
  have h := uniqueness _ u v
  rcases hu with ⟨a,b⟩|⟨a,b⟩ <;> rcases hv with ⟨c,d⟩|⟨c,d⟩ <;>
    rcases h with ⟨e,f⟩|⟨e,f⟩ <;> simp only [a,b,c,d] at e f <;> tauto

end Cologne
