import R5Sharp
import R5Reply
import ForkOptimal
import SwitchGate
import Tricolor
import EdgeClock
import HarborReply
import BrimRank
import BrimPrice
import BrimOpen
import BrimStrip
import BrimReadout
import LatchPrice
import TideTest
import TideLower
import Tide
import TidePost
import TideRay
import TideClock
import TideWing
import TideMenu
import TideLock
import ShoalBoard
import ShoalLens
import ShoalPrice
import GustCore
import GustTest
import GustLadder
import ShelfDoc
import ShelfData
import ShelfTest
import ShelfLower
import ShelfOffer
import Shelf
import GustCap
import GustEcho
import GustClock
import GustChoice
import GustBoard
import GustPrice
import Prism
import Compass
import CompassTable
import CompassFaces
import CompassWidth
import CompassExamples
import Triples
import ArcAmplify
import ArcLinear
import ArcHubs
import ArcMass
import ArcWeight
import Checksum
import ArcCheck
import ArcPrice
import ArcChess
import Depot
import WheelBox
import WheelDigit
import WheelWords
import WheelGame
import Duet
import DuetChess
import WheelGap
import LiftBlend
import LiftCurve
import LiftNoStar
import LiftSift
import LiftWeight
import LiftSharp
import LiftProduct
import Basin
import BasinExample
import PoolWire
import PoolBound
import PoolPlace
import PoolDigit
import PoolPlain
import PoolStack
import PoolGap
import RainTree
import RainCover
import RainPlan
import DriftForms
import DriftTree
import SailBridge
import SailStack
import SailFloor
import KiteAxis
import KiteRules
import KiteGate
import KiteGame
import KiteScan
import KiteDeck
import KiteSharp
import Kite

#check R5.step
#check R5.response
#check R5.potential_bound
#check R5.Sharp.exact_nine
#check Quint.exact_clock
#check Quint.five_equal
#check Quint.four_bound
#check Quint.minimal

#print axioms R5.Witness.valid
#print axioms R5.step
#print axioms R5.run_eq
#print axioms R5.response
#print axioms R5.potential_bound
#print axioms R5.lower_five
#print axioms R5.Sharp.exact_nine
#print axioms R5.Sharp.five_is_sharp
#print axioms Reef.Final.valid
#print axioms Reef.four
#print axioms Tack.Final.valid
#print axioms Tack.upper
#print axioms Quint.exact_clock
#print axioms Quint.five_equal
#print axioms Quint.separated
#print axioms Quint.gain_accuracy
#print axioms Quint.four_bound
#print axioms Quint.minimal
#print axioms Blind.tax
#print axioms Tame.optimal
#print axioms Tame.real_optimal
#print axioms Tricolor.three
#print axioms Flint.family
#print axioms SwitchGate.family
#print axioms Edge.table
#print axioms ClockPrice.price
#print axioms Harbor.exact_time
#print axioms Harbor.arithmetic
#print axioms Harbor.saturated
#print axioms Harbor.response
#print axioms Pulse.stable
#print axioms Pulse.bounds
#print axioms Brim.exact_time
#print axioms Brim.ranks
#print axioms Brim.binary_ranks
#print axioms Brim.truth
#print axioms Brim.one_round
#print axioms Brim.robust_round
#check Brim.exact_time
#check Brim.ranks
#check Brim.binary_ranks
#check Brim.one_round
#check Brim.robust_round
#print axioms Brim.counts
#print axioms Pulse.necessary
#print axioms Brim.illusion
#print axioms Brim.wins_only
#print axioms Brim.choose_best
#print axioms Brim.can
#print axioms Brim.must
#print axioms Brim.even_clock
#print axioms Brim.indifferent
#print axioms Brim.robust_moves
#print axioms Brim.telescope
#print axioms Brim.raw_growth
#print axioms Latch.Split.strict
#print axioms Latch.strict
#print axioms Brim.all_sizes
#check Brim.wins_only
#check Brim.even_clock
#check Brim.must
#check Brim.raw_growth
#check Brim.all_sizes
#print axioms Tide.size
#print axioms Tide.classify
#print axioms Tide.under_iff
#print axioms Tide.floor
#print axioms Shoal.exact_time
#print axioms Shoal.best
#print axioms Shoal.optimal
#print axioms Shoal.wins_only
#print axioms Shoal.lock
#print axioms Shoal.one_game
#print axioms Shoal.moves
#print axioms Shoal.timely
#print axioms Shoal.Lens.price
#print axioms Shoal.Table.decision
#print axioms Shoal.Table.after
#print axioms Shoal.Table.jump
#print axioms Shoal.Table.robust
#check Tide.classify
#check Shoal.one_game
#check Shoal.Table.response
#check Shoal.Table.jump
#print axioms Gust.eliminate
#print axioms Shelf.valid
#print axioms Shelf.counts
#print axioms Shelf.classify
#print axioms Shelf.final_price
#print axioms Shelf.under
#print axioms Shelf.too_slow
#print axioms Gust.unchanged
#print axioms Gust.all_decoys
#print axioms Gust.exact_time
#print axioms Gust.suboptimal
#print axioms Gust.one_game
#print axioms Gust.horizontal
#print axioms Gust.Table.action
#print axioms Gust.Table.score
#print axioms Gust.Table.jump
#print axioms Gust.Table.robust
#check Shelf.under
#check Gust.unchanged
#check Gust.one_game
#check Gust.horizontal
#check Gust.Table.jump
#check Gust.Table.robust
#print axioms Prism.exact_time
#print axioms Prism.parity
#print axioms Compass.solve
#print axioms Compass.Frame.motion
#print axioms Compass.Frame.parity
#print axioms Compass.Frame.Form.rectangle
#print axioms Compass.Frame.two_impossible
#print axioms Compass.Frame.sharp
#check Compass.solve
#check Compass.Frame.two_impossible
#check Compass.Frame.sharp
#print axioms Compass.one
#print axioms Compass.product
#print axioms Compass.impossible
#check Compass.one
#check Compass.impossible
#print axioms Compass.Triples.all
#print axioms Compass.Triples.extra
#check Compass.Triples.all
#print axioms TwoBills.telescope
#print axioms TwoBills.linear
#print axioms Bend.angle
#print axioms Arc.gain_eq
#print axioms Arc.shrink
#print axioms Arc.sharp
#print axioms Arc.net
#print axioms Bend.coverage
#print axioms Gust.Table.arc
#check Arc.sharp
#check Bend.coverage
#check Gust.Table.arc
#print axioms Depot.game
#print axioms Wheel.ordinary
#print axioms Wheel.noCarry
#print axioms Wheel.game
#print axioms Wheel.saving
#print axioms Duet.Pattern.Fits.step
#print axioms Duet.Board.minimum
#print axioms Wheel.reversal
#check Wheel.game
#check Wheel.reversal
#check Duet.Board.minimum
#print axioms Lift.compare
#print axioms Lift.telescope
#print axioms Lift.linear
#print axioms Lift.mean
#print axioms Lift.shrink
#print axioms Lift.sharp
#print axioms Lift.modularCosine
#check Lift.modularCosine
#check Lift.sharp
#print axioms Basin.bucket
#print axioms Basin.ledger
#print axioms Basin.sample
#check Basin.sample
#print axioms Pool.splice
#print axioms Pool.plainRows
#print axioms Pool.selectedRows
#print axioms Pool.equalSizes
#print axioms Pool.Rack.minimum
#print axioms Pool.Board.minimum
#print axioms Pool.stack
#print axioms Pool.game
#print axioms Pool.reversal
#print axioms Pool.sample
#check Pool.Seat.Result
#check Pool.game
#check Pool.reversal
#check Pool.sample
#print axioms Rain.root
#print axioms Rain.owners
#print axioms Rain.binomial
#print axioms Rain.choose_side
#print axioms Rain.owned
#print axioms Rain.disjoint_holes
#check Rain.owners
#check Rain.root
#print axioms Drift.prior
#print axioms Drift.units
#print axioms Drift.right
#print axioms Drift.left
#print axioms Drift.exact_product
#print axioms Drift.charged_count
#print axioms Drift.balanced
#print axioms Drift.total
#check Drift.total
#print axioms Sail.bridge
#print axioms Sail.transport
#print axioms Sail.parallel
#print axioms Sail.same_cuts
#print axioms Sail.combined
#print axioms Sail.binomial
#print axioms Sail.bound
#print axioms Sail.lower
#print axioms Sail.sharp_floor
#check Sail.bound
#check Sail.sharp_floor
#print axioms Kite.complete
#print axioms Kite.ticket
#print axioms Kite.unique_keys
#print axioms Kite.min89
#print axioms Kite.min77
#print axioms Kite.min105
#check Kite.min89
#check Kite.min105
#print axioms Kite.inverse
#print axioms Kite.exactly
#print axioms Kite.minimum
#check Kite.inverse
#check Kite.exactly
#check Kite.minimum
