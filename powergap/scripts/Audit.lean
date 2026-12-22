module
/- Adapted from the declaration audit in GrowthGap/Checks.lean by
Anish Gupta, revision 2e68fdef246ac4b50fc6c8b9e72a158409d532f5. Apache-2.0. -/
import all PowerGap.Reserve
import all PowerGap.Universe
import all PowerGap.Volume
import all PowerGap.Ascent
import all PowerGap.Baseline
import all PowerGap.Transfer
import all PowerGap.Grid
import all PowerGap.Splice
import all PowerGap.Escape
import all PowerGap.Sections
import all PowerGap.Subquotient
import all PowerGap.Normal
import all PowerGap.Derived
import all PowerGap.Quartic
import all PowerGap.Factors
import all PowerGap.MatrixOrder
import all PowerGap.Fee
import all PowerGap.Perm
import all PowerGap.Linear
import all PowerGap.PrimeActions
import all PowerGap.TwoLayers
import all PowerGap.Commute
import all PowerGap.Separation
import all PowerGap.Layers
import all PowerGap.Binary
import all PowerGap.PathCount
import all PowerGap.Stop
import all PowerGap.Perfect
import all PowerGap.Quotient
import all PowerGap.Radii
import all PowerGap.Alternative
import all PowerGap.Outside
import all PowerGap.Witness
import all PowerGap.Common
import all PowerGap.LogSquare
import all PowerGap.Metric
import all PowerGap.Both
import all PowerGap.Minimum
import all PowerGap.Test
import all PowerGap.Point
import all PowerGap.Form
import all PowerGap.Select
import all PowerGap.Clip
import all PowerGap.Tail
import all PowerGap.Retain
import all PowerGap.ScaleCut
import all PowerGap.Wave
import all PowerGap.Smooth
import all PowerGap.Ramp
import all PowerGap.Block
import all PowerGap.Source
import all PowerGap.Reach
import all PowerGap.Score
import all PowerGap.Peak
import all PowerGap.AtPeak
import all PowerGap.Probe
import all PowerGap.Charge
import all PowerGap.Retained
import all PowerGap.Model
import all PowerGap.Lost
import all PowerGap.Reentry
import all PowerGap.LayersCost
import all PowerGap.Angles
import all PowerGap.Trial
import all PowerGap.TwoSides
import all PowerGap.Discrete
import all PowerGap.Obstruction
import all PowerGap.Local
import all PowerGap.Matrices
import all PowerGap.StepSize
import all PowerGap.Iteration
import all PowerGap.Certificate
import all PowerGap.Slots
import all PowerGap.Exchange
import all PowerGap.Upgrade
import all PowerGap.Main
import all PowerGap.Polar
import all PowerGap.TraceProducts
import all PowerGap.Rotations
import all PowerGap.Horizon
import all PowerGap.Saving
import all PowerGap.Gain
import all PowerGap.Diameter
import all PowerGap.VolumeCost
import all PowerGap.Budget
import all PowerGap.SplitMetric
import all PowerGap.Parts
import all PowerGap.Selection
import all PowerGap.Spacing
import all PowerGap.TraceBlock
import all PowerGap.BlockTarget
import all PowerGap.Round
import all PowerGap.Budgets
import all PowerGap.Strong
import all PowerGap.Labels
import all PowerGap.Fix
import all PowerGap.Axis
import all PowerGap.Spectrum
import all PowerGap.Rigid
import all PowerGap.Threshold
import all PowerGap.Median
import all PowerGap.Embedding
import all PowerGap.LiftRigid
import all PowerGap.LocalCut
import all PowerGap.Weighted
import all PowerGap.WeightedNet
import all PowerGap.WeightedWords
import all PowerGap.Averaging
import all PowerGap.ShortLaw
import all PowerGap.LawCost
import all PowerGap.Means
import all PowerGap.Tilt
import all PowerGap.Reweighted
import all PowerGap.DiagonalOps
import all PowerGap.InvRoot
import all PowerGap.HighCut
import all PowerGap.Commutators
import all PowerGap.ComplexOn
import all PowerGap.RankError
import all PowerGap.SkewCut
import all PowerGap.Imaginary
import all PowerGap.Signs
import all PowerGap.ScalarFit
import all PowerGap.Alternatives
import all PowerGap.CentralPolar
import all PowerGap.CorrectUnit
import all PowerGap.Compress
import all PowerGap.Adjust
import all PowerGap.Stages
import all PowerGap.ScalarBlock
import all PowerGap.StageCost
import all PowerGap.StrongStages
import all PowerGap.Columns
import all PowerGap.Cap
import all PowerGap.Ready
import all PowerGap.ObtainReady
import all PowerGap.Record
import all PowerGap.RecordBounds
import all PowerGap.MatTensor
import all PowerGap.MatFrame
import all PowerGap.Rows
import all PowerGap.ScalarNorm
import all PowerGap.FlatTest
import all PowerGap.SpectralPeak
import all PowerGap.PairBudget
import all PowerGap.Marginal
import all PowerGap.FlatPair
import all PowerGap.SignAverage
import all PowerGap.GramMean
import all PowerGap.QuadMean
import all PowerGap.Contract
import all PowerGap.MultiGram
import all PowerGap.MultiCut
import all PowerGap.SampleMean
import all PowerGap.Raw
import all PowerGap.Purity
import all PowerGap.FlatSlice
import all PowerGap.SampleCost
import all PowerGap.PairSample
import all PowerGap.ProbeRows
import all PowerGap.Response
import all PowerGap.SampleMove
import all PowerGap.TestCost
import all PowerGap.ProbeCell
import all PowerGap.TraceFit
import all PowerGap.RawFit
import all PowerGap.TraceCost
import all PowerGap.SampleDrop
import all PowerGap.SampleCover
import all PowerGap.NoSample
import all PowerGap.ProductBasis
import all PowerGap.ProductAction
import all PowerGap.SliceAction
import all PowerGap.FlatHarmonic
import all PowerGap.Energy
import all PowerGap.Rayleigh
import all PowerGap.Exceptional
import all PowerGap.CaptureCost
import all PowerGap.ProjectionCapture
import all PowerGap.FirstMap
import all PowerGap.Peel
import all PowerGap.Spread
import all PowerGap.ReturnSmall
import all PowerGap.OneRemoval
import all PowerGap.ManyRemovals
import all PowerGap.ScalarBasis
import all PowerGap.SlotInsert
import all PowerGap.SlotAction
import all PowerGap.SlotTest
import all PowerGap.PairAssembly
import all PowerGap.PairSpace
import all PowerGap.PairResolution
import all PowerGap.RegroupSlot
import all PowerGap.SlotProjection
import all PowerGap.PairMove
import all PowerGap.MomentBudget
import all PowerGap.PartialMotion
import all PowerGap.ProductMean
import all PowerGap.DesignCost
import all PowerGap.MomentLaw
import all PowerGap.SymLaw
import all PowerGap.Design
import all PowerGap.DesignBlock
import all PowerGap.CayleyStep
import all PowerGap.PolyTest
import all PowerGap.FirstOrder
import all PowerGap.PolyMean
import all PowerGap.RealTrace
import all PowerGap.MatrixTest
import all PowerGap.WordTest
import all PowerGap.OrbitTest
import all PowerGap.AlternatingWord
import all PowerGap.WeightedDerivative
import all PowerGap.TraceWeight
import all PowerGap.LoopTest
import all PowerGap.RankSkew
import all PowerGap.SkewSum
import all PowerGap.SmallProjection
import all PowerGap.ScalarAverage
import all PowerGap.ProjectedSkew
import all PowerGap.TracePair
import all PowerGap.Casimir
import all PowerGap.TraceResidual
import all PowerGap.SkewExpect
import all PowerGap.MeanSquare
import all PowerGap.LoopFirst
import all PowerGap.FirstMoment
import all PowerGap.TraceSample
import all PowerGap.MomentSizes
import all PowerGap.JointSample
import all PowerGap.ComplexTrace
import all PowerGap.TraceDisk
import all PowerGap.TraceExpand
import all PowerGap.LoopEquation
import all PowerGap.ConjugateMoments
import all PowerGap.MomentSeries
import all PowerGap.MomentInduction
import all PowerGap.FirstPowers
import all PowerGap.CommutatorGrid
import all PowerGap.CommutatorStep
import all PowerGap.DesignSteps
import all PowerGap.BiasLoss
import all PowerGap.BiasBudget
import all PowerGap.BiasedWord
import all PowerGap.TraceCap
import all PowerGap.CapOverlap
import all PowerGap.SphericalCode
import all PowerGap.CodePrice
import all PowerGap.AngleCluster
import all PowerGap.NormalizedFrame
import all PowerGap.SingularCut
import all PowerGap.RectangularFactors
import all PowerGap.FactorPrice
import all PowerGap.NearScalar
import all PowerGap.ScalarCluster
import all PowerGap.AdTrace
import all PowerGap.AdMoment
import all PowerGap.AdAverage
import all PowerGap.SparseAd
import all PowerGap.AverageMotion
import all PowerGap.AlmostFixedCount
import all PowerGap.RotationDistance
import all PowerGap.RotationNets
import all PowerGap.LengthScales
import all PowerGap.NetScales
import all PowerGap.CoverMargin
import all PowerGap.NetPlateau
import all PowerGap.LargeOrbit
import all PowerGap.RestrictedTrace
import all PowerGap.PlaneAverage
import all PowerGap.MeanSelection
import all PowerGap.PartOrbit
import all PowerGap.CountingBlock
import all PowerGap.TestMargins
import all PowerGap.ResidualTest
import all PowerGap.SuccessiveTests
import all PowerGap.AdaptiveCount
import all PowerGap.BasisAverage
import all PowerGap.DirectionalTest
import all PowerGap.LiftTest
import all PowerGap.WeakObstruction
import all PowerGap.WeakScale
import all PowerGap.WeakLength
import all PowerGap.WeakLaw
import all PowerGap.GaussianPeak
import all PowerGap.PeakCount
import all PowerGap.GaussianReach
import all PowerGap.TruncatedAxis
import all PowerGap.Transverse
import all PowerGap.RadialMargin
import all PowerGap.MeanHit
import all PowerGap.AverageLoss
import all PowerGap.LossTarget
import all PowerGap.ExponentialLaw
import all PowerGap.LogPotential
import all PowerGap.TiltMotion
import all PowerGap.Dyad
import all PowerGap.Utility
import all PowerGap.UtilityOrder
import all PowerGap.ClippedReward
import all PowerGap.Cooling
import all PowerGap.RandomPotential
import all PowerGap.BasisMeans
import all PowerGap.OutputIntegral
import all PowerGap.MeanPenalty
import all PowerGap.GaussianScale
import all PowerGap.OrthoIsotropy
import all PowerGap.PenaltyShape
import all PowerGap.ResidualMoment
import all PowerGap.Covariance
import all PowerGap.CovarianceBound
import all PowerGap.Temperature
import all PowerGap.UtilityWeight
import all PowerGap.TiltRotation
import all PowerGap.RotatedMean
import all PowerGap.PenaltyRotation
import all PowerGap.WeakCaptureCost
import all PowerGap.WeakCapture
import all PowerGap.WeakMedian
import all PowerGap.FewLarge
import all PowerGap.ResidualCut
import all PowerGap.ProjectedField
import all PowerGap.OneInput
import all PowerGap.ScalarMoment
import all PowerGap.ScalarBounds
import all PowerGap.SelectedMoment
import all PowerGap.GaussianPairs
import all PowerGap.GaussianMix
import all PowerGap.GaussianFour
import all PowerGap.WickIdentity
import all PowerGap.FirstAbsolute
import all PowerGap.TiltDeviation
import all PowerGap.GaussianDeviation
import all PowerGap.GaussianIncrease
import all PowerGap.LengthDeficit
import all PowerGap.ForcedEnergy
import all PowerGap.PlaneMotion
import all PowerGap.SpinScore
import all PowerGap.ScoreCost
import all PowerGap.QuarterTurn
import all PowerGap.RotationVariance
import all PowerGap.SkewMotion
import all PowerGap.SkewEstimate
import all PowerGap.RadiusVariation
import all PowerGap.LinearProbe
import all PowerGap.ProbeClip
import all PowerGap.ProbeBudget
import all PowerGap.SkewSmall
import all PowerGap.ProbeFourth
import all PowerGap.ProbeError
import all PowerGap.SmallProbe
import all PowerGap.ProbeParts
import all PowerGap.ScalarProbeFit
import all PowerGap.ApproximateProbe
import all PowerGap.FixedProbe
import all PowerGap.MixedForm
import all PowerGap.MixedMotion
import all PowerGap.MixedSize
import all PowerGap.UpperWitness
import all PowerGap.MixedBudget
import all PowerGap.MixedCell
import all PowerGap.MixedBound
import all PowerGap.QuadraticField
import all PowerGap.PairCoefficients
import all PowerGap.QuadraticRecovery
import all PowerGap.QuadraticSquare
import all PowerGap.QuadraticBessel
import all PowerGap.GramArray
import all PowerGap.GramSeries
import all PowerGap.GramBounds
import all PowerGap.StackedSeries
import all PowerGap.DoubleSeries
import all PowerGap.QuadraticCopies
import all PowerGap.DecoupleQuadratic
import all PowerGap.QuadraticCriterion
import all PowerGap.SingletonBound
import all PowerGap.MixedEntries
import all PowerGap.SecondDegree
import all PowerGap.TranslateGaussian
import all PowerGap.SymmetricWeight
import all PowerGap.ShiftApproximation
import all PowerGap.EvenShift
import all PowerGap.QuadraticTranslation
import all PowerGap.AverageExpansion
import all PowerGap.SquareField
import all PowerGap.HigherPart
import all PowerGap.OrthogonalTests
import all PowerGap.GaussianKernel
import all PowerGap.SecondRegression
import all PowerGap.CorrelationSplit
import all PowerGap.SmallCorrelation
import all PowerGap.GaussianPairLaw
import all PowerGap.CommonGaussian
import all PowerGap.NoiseSquare
import all PowerGap.FourthBootstrap
import all PowerGap.FourthRemainder
import all PowerGap.EvenField
import all PowerGap.GaussianMatrix
import all PowerGap.SignSums
import all PowerGap.SignDirections
import all PowerGap.VectorAverage
import all PowerGap.SignedVariance
import all PowerGap.PickSample
import all PowerGap.EmpiricalField
import all PowerGap.SampleLower
import all PowerGap.TestMotion
import all PowerGap.AdjointSample
import all PowerGap.RecordedControl
import all PowerGap.ControlPrice
import all PowerGap.SamplePrice
import all PowerGap.RotationTheorem
import all PowerGap.Fractional
import all PowerGap.TightRound
import all PowerGap.FractionalExchange
import all PowerGap.DimensionTransfer
import all PowerGap.ExactPacking
import all PowerGap.SymmetricCode
import all PowerGap.GramCode
import all PowerGap.OneSidedCode
import all PowerGap.SymmetricCost
import all PowerGap.PowerCode
import all PowerGap.DensityBudget
import all PowerGap.LinearCode
import all PowerGap.ProbeTail
import all PowerGap.WeightedQuadratic
import all PowerGap.EnergyVariance
import all PowerGap.CappedLoss
import all PowerGap.RadialField
import all PowerGap.CappedCut
import all PowerGap.ProjectedProbe
import all PowerGap.SingleRecord
import all PowerGap.BalancedBasis
import all PowerGap.PeakVector
import all PowerGap.AsymmetricMoment
import all PowerGap.MixedProduct
import all PowerGap.MixedDesign
import all PowerGap.ThirdBias
import all PowerGap.WeightedRows
import all PowerGap.RotationJet
import all PowerGap.JetSeparation
import all PowerGap.JetTable
import all PowerGap.AdPolynomial
import all PowerGap.AdResidual
import all PowerGap.ProjectedBessel
import all PowerGap.FieldLine
import all PowerGap.FieldOrthogonal
import all PowerGap.FieldReflection
import all PowerGap.ManyLines
import all PowerGap.LineGrid
import all PowerGap.CrossSlots
import all PowerGap.CrossGrid
import all PowerGap.FieldColumn
import all PowerGap.ColumnRecord
import all PowerGap.ColumnControl
import all PowerGap.SpanResidual
import all PowerGap.LocalRigidity
import all PowerGap.CellRefinement
import all PowerGap.JetSizes
import all PowerGap.JetRoom
import all PowerGap.GraphVolume
import all PowerGap.GraphSpectrum
import all PowerGap.GraphDecay
import all PowerGap.JointPowers
import all PowerGap.WedgeBudget
import all PowerGap.JointCluster
import all PowerGap.ScalarDeviation
import all PowerGap.PhaseCluster
import all PowerGap.TraceAlternative
import all PowerGap.SplitPrice
import all PowerGap.BlockScale
import all PowerGap.ResidualSquare
import all PowerGap.EnergySpread
import all PowerGap.RowContraction
import all PowerGap.PaddedEnergy
import all PowerGap.JointEnergy
import all PowerGap.RowLifting
import all PowerGap.RowSchur
import all PowerGap.PaddedMotion
import all PowerGap.RowMotion
import all PowerGap.PaddedBudget
import all PowerGap.RestrictedField
import all PowerGap.RestrictedDegree
import all PowerGap.RestrictedVariance
import all PowerGap.ResidualRank
import all PowerGap.RestrictedLower
import all PowerGap.ResidualGeometry
import all PowerGap.CapturedNorm
import all PowerGap.TrialTest
import all PowerGap.ResidualMotion
import all PowerGap.Recovery
import all PowerGap.RecoveryStep
import all PowerGap.FourSamples
import all PowerGap.PathBudget
import all PowerGap.PathEstimate
import all PowerGap.PairBranch
import all PowerGap.BranchMotion
import all PowerGap.PathMotion
import all PowerGap.PathTransfer
import all PowerGap.RotationMean
import all PowerGap.MixedMean
import all PowerGap.RoundedMean
import all PowerGap.HeavyFibre
import all PowerGap.PairMatching
import all PowerGap.MeanAscent
import all PowerGap.MiddleLetter
import all PowerGap.MeanVariance
import all PowerGap.AlphabetSpread
import all PowerGap.MeanPacking
import all PowerGap.ScoreCeiling
import all PowerGap.ScoreOdds
import all PowerGap.AscentPrecision
import all PowerGap.DesignAscent
import all PowerGap.AscentCost
import all PowerGap.ScoreIteration
import all PowerGap.OrbitExclusion
import all PowerGap.ScaledRoom
import all PowerGap.LimitedPacking
import all PowerGap.PackingStep
import all PowerGap.PackingScale
import all PowerGap.PackingIteration
import all PowerGap.PackingUpgrade
import all PowerGap.LimitedExpansion
import all PowerGap.FiniteSampler
import all PowerGap.IndependentBatch
import all PowerGap.CenteredSum
import all PowerGap.GramStep
import all PowerGap.GramBound
import all PowerGap.ProductError
import all PowerGap.AccumulatedError
import all PowerGap.UniformSample
import all PowerGap.FibreScore
import all PowerGap.ScoreChoice
import all PowerGap.LinearSample
import all PowerGap.ScoreEstimate
import all PowerGap.SampleSelection
import all PowerGap.PackingRecords
import all PowerGap.SignedConjugation
import all PowerGap.DefectOperator
import all PowerGap.LinearMixing
import all PowerGap.SignedDrift
import all PowerGap.SignedNoise
import all PowerGap.SignedError
import all PowerGap.SampleWords
import all PowerGap.ShellAmplification
import all PowerGap.DoublingShell
import all PowerGap.LiftPacking
import all PowerGap.DrawCount
import all PowerGap.ShellCost
import all PowerGap.CoarseLetters
import all PowerGap.CoarseCeiling
import all PowerGap.PositiveRows
import all PowerGap.WeightedFrame
import all PowerGap.ScoreRows
import all PowerGap.KernelRows
import all PowerGap.ProjectionRows
import all PowerGap.KernelCost
import all PowerGap.PhaseDiameter
import all PowerGap.PhaseCell
import all PowerGap.GraphRows
import all PowerGap.GraphCluster
import all PowerGap.OrbitRestart
import all PowerGap.RestartBudget
import all PowerGap.FirstAscent
import all PowerGap.RestartLength
import all PowerGap.SecondAscent
import all PowerGap.TwoAscents
import all PowerGap.RatioMinimal
import all PowerGap.RatioRestart
import all PowerGap.RatioModel
import all PowerGap.RatioScales
import all PowerGap.RatioSplit
import all PowerGap.RatioBridge
import all PowerGap.RatioSeries
import all PowerGap.RatioRank
import all PowerGap.RatioOverlap
import all PowerGap.RatioMotion
import all PowerGap.RatioPairs
import all PowerGap.RatioWave
import all PowerGap.RatioRamp
import all PowerGap.RatioAverage
import all PowerGap.RatioSource
import all PowerGap.RatioTests
import all PowerGap.RatioCharges
import all PowerGap.RatioRead
import all PowerGap.RatioSignals
import all PowerGap.RatioShift
import all PowerGap.RatioPeak
import all PowerGap.RatioBulk
import all PowerGap.RatioTrace
import all PowerGap.RatioResidual
import all PowerGap.RatioRetain
import all PowerGap.RatioCut
import all PowerGap.RatioNormal
import all PowerGap.RatioTower
import all PowerGap.RatioFrame
import all PowerGap.RatioAngles
import all PowerGap.RatioSeparated
import all PowerGap.RatioCell
import all PowerGap.RatioCoordinates
import all PowerGap.RatioNets
import all PowerGap.RatioPad
import all PowerGap.RatioKernel
import all PowerGap.RatioQuotient
import all PowerGap.RatioThrough
import all PowerGap.RatioAlternative
import all PowerGap.RatioParameters
import all PowerGap.RatioCharge
import all PowerGap.RatioPolynomial
import all PowerGap.RatioTraceCost
import all PowerGap.RatioRadius
import all PowerGap.RatioDepth
import all PowerGap.RatioRestartCost
import all PowerGap.RatioTime
import all PowerGap.RatioScoreCost
import all PowerGap.RatioWindow
import all PowerGap.RatioEstimate
import all PowerGap.RatioGeometric
import all PowerGap.RatioExact
import all PowerGap.RatioSquare
import all PowerGap.RatioRankBound
import all PowerGap.RatioRadii
import all PowerGap.RatioTrim
import all PowerGap.RatioUniform
import all PowerGap.RatioUniverse
import all PowerGap.RatioCertificate
import all PowerGap.RatioCertified
import all PowerGap.RatioCosets
import all PowerGap.RatioCover
import all PowerGap.RatioDiameter
import all PowerGap.RatioBallReturn
import all PowerGap.RatioOrderRoom
import all PowerGap.RatioOrderScale
import all PowerGap.RatioOrderInduction
import all PowerGap.RatioOrderRange
import all PowerGap.RatioOrderLarge
import all PowerGap.RatioOrderUniform
import all PowerGap.RatioComplete
import all PowerGap.RatioRemark
import all PowerGap.RatioBetween
import all PowerGap.PositiveSum
import all PowerGap.RepeatedSlots
import all PowerGap.TripleSum
import all PowerGap.OverlapSum
import all PowerGap.SlotExchange
import all PowerGap.LiftMarginal
import all PowerGap.RawAction
import all PowerGap.FlippedNorm
import all PowerGap.BlockReframe
import all PowerGap.TransposeBlocks
import all PowerGap.TwoSlots
import all PowerGap.ThreeSlots
import all PowerGap.BlockPurity
import all PowerGap.BlockProducts
import all PowerGap.SlotPairs
import all PowerGap.TotalPurity
import all PowerGap.OrderSum
import all PowerGap.OrderVariance
import all PowerGap.LowOrders
import all PowerGap.PairedErrors
import all PowerGap.SamplingScale
import all PowerGap.SkewMass
import all PowerGap.SkewProduct
import all PowerGap.CollectedLoop
import all PowerGap.SharpTrace
import all PowerGap.SkewSample
import all PowerGap.OffBlock
import all PowerGap.SquareRecord
import all PowerGap.AnchoredCover
import all PowerGap.FourParts
import all PowerGap.CommonCut
import all PowerGap.MixedCauchy
import all PowerGap.ContractEnergy
import all PowerGap.CrossGram
import all PowerGap.CrossExpansion
import all PowerGap.CrossedBlocks
import all PowerGap.MeetingPairs
import all PowerGap.PartialOverlap
import all PowerGap.NeighborBound
import all PowerGap.SharpPurity
import all PowerGap.LateSelection
import all PowerGap.LateSlack
import all PowerGap.LatePacking
import all PowerGap.FixedScales
import all PowerGap.LateIndex
import all PowerGap.LateBudget
import all PowerGap.SharpLists
import all PowerGap.TurnProjection
import all PowerGap.MovingProjection
import all PowerGap.ProjectionRetention
import all PowerGap.ProjectionError
import all PowerGap.ProjectionMean
import all PowerGap.RetentionRate
import all PowerGap.ProjectionStep
import all PowerGap.TurnLength
import all PowerGap.TurnTolerance
import all PowerGap.TurnLaw
import all PowerGap.RetentionBudget
import all PowerGap.ArrayWords
import all PowerGap.TurnArray
import all PowerGap.RotatedCell
import all PowerGap.TurnCut
import all PowerGap.FineMovement
import all PowerGap.ProjectionProduct
import all PowerGap.TurnSpectrum
import all PowerGap.TurnCover
import all PowerGap.TurnPrice
import all PowerGap.ShieldedRule
import all PowerGap.ShieldedSample
import all PowerGap.ScalarEntry
import all PowerGap.ScreenPair
import all PowerGap.RowRoom
import all PowerGap.LocalRecursion
import all PowerGap.LocalPowers
import all PowerGap.ScreenTerm
import all PowerGap.ScreenRow
import all PowerGap.ScreenRead
import all PowerGap.ShieldedJoint
import all PowerGap.ScreenBudget
import all PowerGap.ScreenDesign
import all PowerGap.FiberUpdate
import all PowerGap.FiberGram
import all PowerGap.CrossInsert
import all PowerGap.GroupedEnergy
import all PowerGap.ProtectedSpread
import all PowerGap.SlotEnergy
import all PowerGap.SlotRank
import all PowerGap.SafeInserts
import all PowerGap.FourSlots
import all PowerGap.FourCap
import all PowerGap.BisectSigns
import all PowerGap.BalancedPieces
import all PowerGap.QuarticTest
import all PowerGap.DisjointQuartets
import all PowerGap.QuarticSum
import all PowerGap.QuarticPurity
import all PowerGap.SlotTriples
import all PowerGap.TriplePurity
import all PowerGap.QuarticRemainder
import all PowerGap.QuarticVariance
import all PowerGap.QuarticLists
import all PowerGap.QuarticScale
import all PowerGap.CornerSquare
import all PowerGap.CornerProjection
import all PowerGap.EdgeMoment
import all PowerGap.EdgeMass
import all PowerGap.LineKernel
import all PowerGap.ClearCorner
import all PowerGap.EdgeRead
import all PowerGap.LineRead
import all PowerGap.JointSeparation
import all PowerGap.ScaledOverlap
import all PowerGap.RankAllowance
import all PowerGap.Paint
import all PowerGap.FiveSlots
import all PowerGap.PaintVariance
import all PowerGap.FiveCap
import all PowerGap.FifthProduct
import all PowerGap.PaintEnergy
import all PowerGap.PaintPair
import all PowerGap.PaintProduct
import all PowerGap.PaintSum
import all PowerGap.PaintPurity
import all PowerGap.SlotQuadruples
import all PowerGap.QuadruplePurity
import all PowerGap.FifthRemainder
import all PowerGap.FifthVariance
import all PowerGap.FifthLists
import all PowerGap.FifthScale
import all PowerGap.DoubleMeeting
import all PowerGap.OverlapClasses
import all PowerGap.ClassBound
import all PowerGap.TripleIntersections
import all PowerGap.TripleScale
import all PowerGap.TripleLists
import all PowerGap.TripleTerms
import all PowerGap.SkewCoefficient
import all PowerGap.JoinedWeight
import all PowerGap.JoinedTrace
import all PowerGap.JoinedPowers
import all PowerGap.JoinedLoop
import all PowerGap.JoinedSum
import all PowerGap.JoinedRule
import all PowerGap.JoinedSample
import all PowerGap.SeparateLists
import all PowerGap.RowWeight
import all PowerGap.EndWeight
import all PowerGap.WeightedReverse
import all PowerGap.FiveWeighted
import all PowerGap.PairFrame
import all PowerGap.PositiveEnergy
import all PowerGap.CommonAction
import all PowerGap.CommonBound
import all PowerGap.PairIncidence
import all PowerGap.IncidentSquare
import all PowerGap.PairCovariance
import all PowerGap.IncidentPurity
import all PowerGap.IncidentLists
import all PowerGap.IncidentTerms
import all PowerGap.ExchangeUnion
import all PowerGap.SlotComposition
import all PowerGap.SlotAdjoints
import all PowerGap.SuffixBound
import all PowerGap.SuffixSum
import all PowerGap.DisjointProduct
import all PowerGap.SevenColors
import all PowerGap.SevenBalance
import all PowerGap.SevenProduct
import all PowerGap.SevenPurity
import all PowerGap.CutSets
import all PowerGap.DegreePurity
import all PowerGap.SixthRemainder
import all PowerGap.SixthVariance
import all PowerGap.SixthLists
import all PowerGap.SixthTerms
import all PowerGap.SparseProduct
import all PowerGap.SparseBalance
import all PowerGap.SparseSum
import all PowerGap.CommonTwo
import all PowerGap.SparseCovariance
import all PowerGap.SparsePurity
import all PowerGap.SeventhRemainder
import all PowerGap.SeventhVariance
import all PowerGap.SparseEstimates
import all PowerGap.SeventhLists
import all PowerGap.SeventhTerms
import all PowerGap.RowTrace
import all PowerGap.SpanPrice
import all PowerGap.CodeTrace
import all PowerGap.SpectralLift
import all PowerGap.SpectralPower
import all PowerGap.DeterminantRows
import all PowerGap.SpectralMinor
import all PowerGap.SpectralDegree
import all PowerGap.ChebyshevSlope
import all PowerGap.SlopeBound
import all PowerGap.CosineDegree
import all PowerGap.SlopeDegree
import all PowerGap.PowerFilter
import all PowerGap.PeakProduct
import all PowerGap.PeakDecay
import all PowerGap.CosineOperator
import all PowerGap.CoordinateRows
import all PowerGap.AngleFilter
import all PowerGap.PowerSieve
import all PowerGap.FilterCode
import all PowerGap.SpectralSpread
import all PowerGap.MixedDiagonal
import all PowerGap.AngleSpread
import all PowerGap.AngleSeparation
import all PowerGap.PhaseLift
import all PowerGap.PhasePath
import all PowerGap.PhaseAverage
import all PowerGap.RealPhase
import all PowerGap.PowerPhase
import all PowerGap.ScalarPhase
import all PowerGap.TwistAverage
import all PowerGap.TwistUnitary
import all PowerGap.ScalarMean
import all PowerGap.FlatMean
import all PowerGap.FrameExceptions
import all PowerGap.EigenCluster
import all PowerGap.ResonanceKill
import all PowerGap.FlatFactors
import all PowerGap.EarlyWords
import all PowerGap.FineRectangles
import all PowerGap.FlatCover
import all PowerGap.EarlyOrbit
import all PowerGap.EarlyCluster
import all PowerGap.FilterExpense
import all PowerGap.FilterCard
import all PowerGap.SieveScales
import all PowerGap.EarlyBounds
import all PowerGap.OpeningWord
import all PowerGap.OpeningFamily
import all PowerGap.FixedRange
import all PowerGap.FixedUnit
import all PowerGap.FixedImages
import all PowerGap.ThinImages
import all PowerGap.OpeningMass
import all PowerGap.OpeningCuts
import all PowerGap.OpeningSafe
import all PowerGap.OpeningWindow
import all PowerGap.OpeningScores
import all PowerGap.OpeningConflict
import all PowerGap.OpeningOrbit
import all PowerGap.AdaptiveSquare
import all PowerGap.AdaptiveBudget
import all PowerGap.AdaptiveStop
import all PowerGap.OpeningSpan
import all PowerGap.AdaptiveWord
import all PowerGap.OpeningAscent
import all PowerGap.WideShell
import all PowerGap.WideWords
import all PowerGap.SieveLevels
import all PowerGap.GapFilter
import all PowerGap.GapRank
import all PowerGap.GapImages
import all PowerGap.GapSpan
import all PowerGap.GapCosts
import all PowerGap.GapWindow
import all PowerGap.GapBudget
import all PowerGap.GapConflict
import all PowerGap.GapLength
import all PowerGap.GapWord
import all PowerGap.GapStep
import all PowerGap.SimultaneousSample
import all PowerGap.IndexTests
import all PowerGap.UniversalTuples
import all PowerGap.SeparatedParts
import all PowerGap.CircleSums
import all PowerGap.CircleDeficit
import all PowerGap.CircleAnchor
import all PowerGap.OrderTuple
import all PowerGap.SampledOrder
import all PowerGap.CircleBins
import all PowerGap.OrderCenters
import all PowerGap.CircleKernel
import all PowerGap.TupleKernel
import all PowerGap.KernelInverse
import all PowerGap.OrderInterpolator
import all PowerGap.InterpolationPrice
import all PowerGap.OrderProduct
import all PowerGap.OrderDetector
import all PowerGap.LaurentWords
import all PowerGap.ComplexRows
import all PowerGap.WordDegree
import all PowerGap.ProductDegree
import all PowerGap.PermutationIdentity
import all PowerGap.PowerSums
import all PowerGap.SymmetricDegree
import all PowerGap.JointAxes
import all PowerGap.SineOperator
import all PowerGap.ComplexAxes
import all PowerGap.PhaseList
import all PowerGap.RealPhases
import all PowerGap.TraceRows
import all PowerGap.ResonantList
import all PowerGap.OrderScreen
import all PowerGap.ScreenRank
import all PowerGap.OrderEntropy
import all PowerGap.ScreenCosts
import all PowerGap.ScreenExistence
import all PowerGap.ScreenCard
import all PowerGap.DivisorFactors
import all PowerGap.DivisorBound
import all PowerGap.GcdCost
import all PowerGap.WeightedGcd
import all PowerGap.ClippedOrder
import all PowerGap.MaxPower
import all PowerGap.ScoreRoom
import all PowerGap.StablePowers
import all PowerGap.BalancedTrace
import all PowerGap.BalancedAdjoint
import all PowerGap.WeightedWord
import all PowerGap.RootFactors
import all PowerGap.RootBand
import all PowerGap.RootBands
import all PowerGap.RootPrice
import all PowerGap.RootGcd
import all PowerGap.RootAverage
import all PowerGap.TraceClip
import all PowerGap.FourthTrace
import all PowerGap.TwinMass
import all PowerGap.TwinRows
import all PowerGap.TwinOuter
import all PowerGap.TwinInner
import all PowerGap.TwinBound
import all PowerGap.TwinDistance
import all PowerGap.TwinKernel
import all PowerGap.TwinShift
import all PowerGap.TwinSlices
import all PowerGap.TwinRotate
import all PowerGap.TwinPeel
import all PowerGap.TwinPurity
import all PowerGap.TwinVariance
import all PowerGap.TwinCost
import all PowerGap.TwinLists
import all PowerGap.AdaptiveOrder
import all PowerGap.DivisorScale
import all PowerGap.RemovalBudget
import all PowerGap.SamplingBands
import all PowerGap.AdjustedSample
import all PowerGap.BracketLaw
import all PowerGap.ChangingBrackets
import all PowerGap.CheapScreen
import all PowerGap.CommonBudget
import all PowerGap.CommonGuard
import all PowerGap.CoreAverage
import all PowerGap.CoreCluster
import all PowerGap.CoreCover
import all PowerGap.CoreEstimate
import all PowerGap.CoreFee
import all PowerGap.CoreMidpoint
import all PowerGap.CoreNear
import all PowerGap.CoreSides
import all PowerGap.CoreSteps
import all PowerGap.CoreTrace
import all PowerGap.CoreWords
import all PowerGap.EarlyDrop
import all PowerGap.EarlyRepeat
import all PowerGap.EntryBudget
import all PowerGap.EvaluationWeights
import all PowerGap.FieldSquareRecord
import all PowerGap.FineColumns
import all PowerGap.FitArithmetic
import all PowerGap.FittedCost
import all PowerGap.FittedCut
import all PowerGap.FittedScale
import all PowerGap.FittedVariance
import all PowerGap.FixedCover
import all PowerGap.FixedFee
import all PowerGap.FixedOrbit
import all PowerGap.FixedWindow
import all PowerGap.LongPeel
import all PowerGap.LongPurity
import all PowerGap.MixedEntry
import all PowerGap.MixedWitness
import all PowerGap.OffLineCorrelation
import all PowerGap.OffLineFourth
import all PowerGap.PairGuard
import all PowerGap.PulseArithmetic
import all PowerGap.PulseBudget
import all PowerGap.PulseCommutator
import all PowerGap.PulseConstants
import all PowerGap.PulseControl
import all PowerGap.PulseDigits
import all PowerGap.PulseIteration
import all PowerGap.PulseLength
import all PowerGap.PulseMargins
import all PowerGap.PulseMatrix
import all PowerGap.PulsePacking
import all PowerGap.ReflectedEntry
import all PowerGap.SquareCount
import all PowerGap.SquareRefinement
import all PowerGap.StableRadii
import all PowerGap.TurnBands
import all PowerGap.TwinPropagation
import all PowerGap.DiscAbel
import all PowerGap.DiscAdvance
import all PowerGap.DiscBisect
import all PowerGap.DiscBlocks
import all PowerGap.DiscCharge
import all PowerGap.DiscClean
import all PowerGap.DiscComplex
import all PowerGap.DiscCoordinates
import all PowerGap.DiscCorrection
import all PowerGap.DiscDebit
import all PowerGap.DiscDifference
import all PowerGap.DiscDominate
import all PowerGap.DiscEnergy
import all PowerGap.DiscFactors
import all PowerGap.DiscGood
import all PowerGap.DiscGram
import all PowerGap.DiscGrid
import all PowerGap.DiscHigh
import all PowerGap.DiscInterval
import all PowerGap.DiscLast
import all PowerGap.DiscLeft
import all PowerGap.DiscMaximal
import all PowerGap.DiscOrders
import all PowerGap.DiscPairs
import all PowerGap.DiscParseval
import all PowerGap.DiscPhases
import all PowerGap.DiscPowers
import all PowerGap.DiscRadial
import all PowerGap.DiscRadius
import all PowerGap.DiscRegular
import all PowerGap.DiscRight
import all PowerGap.DiscRows
import all PowerGap.DiscScreen
import all PowerGap.DiscShift
import all PowerGap.DiscSignal
import all PowerGap.DiscTravel
import all PowerGap.DiscTriangle
import all PowerGap.DiscUniform
import all PowerGap.DiscVectors
import all PowerGap.DiscWindow
import all PowerGap.DiscWords
import all PowerGap.GramAcross
import all PowerGap.GramAggregate
import all PowerGap.GramApprox
import all PowerGap.GramAxes
import all PowerGap.GramBessel
import all PowerGap.GramBranch
import all PowerGap.GramBulk
import all PowerGap.GramCeiling
import all PowerGap.GramClose
import all PowerGap.GramColours
import all PowerGap.GramControl
import all PowerGap.GramCovariance
import all PowerGap.GramCut
import all PowerGap.GramCutoff
import all PowerGap.GramDisplacement
import all PowerGap.GramDistance
import all PowerGap.GramDown
import all PowerGap.GramDual
import all PowerGap.GramDust
import all PowerGap.GramEnergy
import all PowerGap.GramEntries
import all PowerGap.GramFee
import all PowerGap.GramFlat
import all PowerGap.GramFlow
import all PowerGap.GramFrame
import all PowerGap.GramFront
import all PowerGap.GramHarmonic
import all PowerGap.GramHide
import all PowerGap.GramIncluded
import all PowerGap.GramIndexed
import all PowerGap.GramLedger
import all PowerGap.GramLine
import all PowerGap.GramLinks
import all PowerGap.GramList
import all PowerGap.GramMarked
import all PowerGap.GramMirror
import all PowerGap.GramOne
import all PowerGap.GramOperate
import all PowerGap.GramOption
import all PowerGap.GramOptionTrace
import all PowerGap.GramOutput
import all PowerGap.GramOverlap
import all PowerGap.GramOwed
import all PowerGap.GramPeel
import all PowerGap.GramRank
import all PowerGap.GramRepeat
import all PowerGap.GramRow
import all PowerGap.GramRule
import all PowerGap.GramSchedule
import all PowerGap.GramShadow
import all PowerGap.GramShorten
import all PowerGap.GramTail
import all PowerGap.GramTarget
import all PowerGap.GramTests
import all PowerGap.GramThread
import all PowerGap.GramTrace
import all PowerGap.GramTrim
import all PowerGap.GramTurn
import all PowerGap.GramTwo
import all PowerGap.GramUnmarked
import all PowerGap.GramVacant
import all PowerGap.GramVector
import all PowerGap.GramWeight
import all PowerGap.GramWithin
import all PowerGap.RayConflict
import all PowerGap.RayErrors
import all PowerGap.RayMass
import all PowerGap.RayMiddle
import all PowerGap.RayMoment
import all PowerGap.RayOperator
import all PowerGap.RayPath
import all PowerGap.RayRounded
import all PowerGap.RayScore
import all PowerGap.RaySeed
import all PowerGap.RayTrial
import all PowerGap.ScreenedPiece
import all PowerGap.StairAmplify
import all PowerGap.StairLength
import all PowerGap.StairLetters
import all PowerGap.StairPacking
import all PowerGap.StairShell
import all PowerGap.TwiceFee
import all PowerGap.TwiceFlat
import all PowerGap.TwiceInserts
import all PowerGap.TwiceReturn
import all PowerGap.TwiceSmall
import all PowerGap.TwiceSpread
import all PowerGap.WalshCell
import all PowerGap.WalshCost
import all PowerGap.WalshFreeze
import all PowerGap.WalshGram
import all PowerGap.WalshMean
import all PowerGap.WalshPad
import all PowerGap.WalshPrice
import all PowerGap.WalshProbe
import all PowerGap.WalshSigns
import all PowerGap.WalshTags
import all PowerGap.SteadyFlow
import all PowerGap.SteadyLedger
import all PowerGap.SteadyMask
import all PowerGap.SteadyScalar
import all PowerGap.TierCost
import all PowerGap.TierCutoff
import all PowerGap.TierDrop
import all PowerGap.TierFit
import all PowerGap.TierGuard
import all PowerGap.TierInduction
import all PowerGap.TierLists
import all PowerGap.TierMain
import all PowerGap.TierRange
import all PowerGap.TierRemoval
import all PowerGap.TierRepeat
import all PowerGap.TierReturn
import all PowerGap.TierSchedule
import all PowerGap.TierSpace
import all PowerGap.TierStep
import all PowerGap.TierTail
import all PowerGap.TierTarget
import all PowerGap.TierTests
import all PowerGap.TierVariance
import all PowerGap.ArcAscent
import all PowerGap.ArcAverage
import all PowerGap.ArcBucket
import all PowerGap.ArcBudget
import all PowerGap.ArcFibres
import all PowerGap.ArcLabels
import all PowerGap.ArcMesh
import all PowerGap.ArcNet
import all PowerGap.ArcOrbit
import all PowerGap.ArcPath
import all PowerGap.ArcPowers
import all PowerGap.ArcPrecision
import all PowerGap.ArcRefine
import all PowerGap.ArcRep
import all PowerGap.ArcRestart
import all PowerGap.ArcSample
import all PowerGap.ArcSpan
import all PowerGap.ArcStep
import all PowerGap.ArcTrial
import all PowerGap.ArcWindow
import all PowerGap.ArcWords
import all PowerGap.CoreContraction
import all PowerGap.CornerCost
import all PowerGap.DiscArcCost
import all PowerGap.DiscArcTest
import all PowerGap.DiscBilinear
import all PowerGap.DiscChosen
import all PowerGap.DiscDual
import all PowerGap.DiscDyadic
import all PowerGap.DiscHankel
import all PowerGap.DiscQuadric
import all PowerGap.DiscSlopes
import all PowerGap.DiscSplitCost
import all PowerGap.DiscSweep
import all PowerGap.DiscTraceRate
import all PowerGap.KernelAction
import all PowerGap.KernelBase
import all PowerGap.KernelControl
import all PowerGap.KernelFlip
import all PowerGap.KernelLoss
import all PowerGap.KernelNear
import all PowerGap.KernelShift
import all PowerGap.KernelUniform
import all PowerGap.PairCell
import all PowerGap.PairConcentration
import all PowerGap.PairLists
import all PowerGap.PairMarginal
import all PowerGap.PairMass
import all PowerGap.PairPrecision
import all PowerGap.PairSeparation
import all PowerGap.PairSmallCost
import all PowerGap.PairWeight
import all PowerGap.SecondReady
import all PowerGap.StableAverage
import all PowerGap.StableCell
import all PowerGap.StableCommon
import all PowerGap.StableCover
import all PowerGap.StableCut
import all PowerGap.StableLetter
import all PowerGap.StablePrice
import all PowerGap.StableRefine
import all PowerGap.StableSquare
import all PowerGap.StableSum
import all PowerGap.StableTagged
import all PowerGap.StepAmplify
import all PowerGap.StepDefect
import all PowerGap.StepLocal
import all PowerGap.StepMix
import all PowerGap.StepRecord
import all PowerGap.StepRise
import all PowerGap.TrackedCorner
import all PowerGap.DiagonalCharge
import all PowerGap.DiagonalClose
import all PowerGap.DiagonalDust
import all PowerGap.DiagonalErased
import all PowerGap.DiagonalError
import all PowerGap.DiagonalEstimate
import all PowerGap.DiagonalLift
import all PowerGap.DiagonalMatrix
import all PowerGap.DiagonalNorm
import all PowerGap.DiagonalPiece
import all PowerGap.DiagonalRemoval
import all PowerGap.DiagonalRows
import all PowerGap.DiagonalSlice
import all PowerGap.DiagonalSum
import all PowerGap.DiagonalTail
import all PowerGap.DiagonalTests
import all PowerGap.DiagonalZero
import all PowerGap.DiscReturnCancel
import all PowerGap.DiscReturnCost
import all PowerGap.DiscReturnDisc
import all PowerGap.DiscReturnEnergy
import all PowerGap.DiscReturnHalfPlane
import all PowerGap.DiscReturnPhases
import all PowerGap.DiscReturnPoint
import all PowerGap.DiscReturnRadius
import all PowerGap.DiscReturnRenew
import all PowerGap.DiscReturnSet
import all PowerGap.DiscReturnShift
import all PowerGap.DiscReturnSize
import all PowerGap.DiscReturnStart
import all PowerGap.DiscReturnTail
import all PowerGap.DiscReturnTrim
import all PowerGap.DiscReturnWave
import all PowerGap.RankBlock
import all PowerGap.RankDepth
import all PowerGap.RankDescent
import all PowerGap.RankExpense
import all PowerGap.RankLength
import all PowerGap.RankPacking
import all PowerGap.RankSchedule
import all PowerGap.RankSelection
import all PowerGap.RankStages
import all PowerGap.RankStop
import all PowerGap.RankUpgrade
import all PowerGap.BinPrice
import all PowerGap.BinStability
import all PowerGap.BinTuples
import all PowerGap.RankLines
import all PowerGap.RectangleMass
import all PowerGap.RectanglePair
import all PowerGap.RectangleRecord
import all PowerGap.RobustParts
import all PowerGap.StairRamp
import all PowerGap.AbelianChild
import all PowerGap.AbelianCorner
import all PowerGap.AbelianEntropy
import all PowerGap.AbelianGram
import all PowerGap.AbelianMultiply
import all PowerGap.AbelianPolar
import all PowerGap.AbelianPrice
import all PowerGap.AbelianRigid
import all PowerGap.AbelianScale
import all PowerGap.LocalAlphabets
import all PowerGap.LocalAmbient
import all PowerGap.LocalBegin
import all PowerGap.LocalBlockActions
import all PowerGap.LocalBlockLast
import all PowerGap.LocalBlockMotion
import all PowerGap.LocalBlockWords
import all PowerGap.LocalBrackets
import all PowerGap.LocalBudget
import all PowerGap.LocalCalibrate
import all PowerGap.LocalCentral
import all PowerGap.LocalChoice
import all PowerGap.LocalChunkAll
import all PowerGap.LocalChunkBridge
import all PowerGap.LocalChunkCell
import all PowerGap.LocalChunkCoarse
import all PowerGap.LocalChunkDescend
import all PowerGap.LocalChunkFit
import all PowerGap.LocalChunkInduction
import all PowerGap.LocalChunkLift
import all PowerGap.LocalChunkLocalize
import all PowerGap.LocalChunkLoop
import all PowerGap.LocalChunkReduce
import all PowerGap.LocalChunkVolume
import all PowerGap.LocalChunkWindow
import all PowerGap.LocalCount
import all PowerGap.LocalDescent
import all PowerGap.LocalError
import all PowerGap.LocalExpand
import all PowerGap.LocalExponent
import all PowerGap.LocalFitAux
import all PowerGap.LocalFitCount
import all PowerGap.LocalFitLength
import all PowerGap.LocalFitUnits
import all PowerGap.LocalHypothesis
import all PowerGap.LocalLadder
import all PowerGap.LocalLedger
import all PowerGap.LocalLevels
import all PowerGap.LocalLog
import all PowerGap.LocalMarkAppend
import all PowerGap.LocalMarkPrefix
import all PowerGap.LocalMarkPrice
import all PowerGap.LocalMarkStop
import all PowerGap.LocalMeta
import all PowerGap.LocalMetric
import all PowerGap.LocalNet
import all PowerGap.LocalNumbers
import all PowerGap.LocalOrbits
import all PowerGap.LocalPacket
import all PowerGap.LocalPass
import all PowerGap.LocalPay
import all PowerGap.LocalPrior
import all PowerGap.LocalProbePower
import all PowerGap.LocalProbeSelect
import all PowerGap.LocalProbes
import all PowerGap.LocalQuadratic
import all PowerGap.LocalRates
import all PowerGap.LocalReach
import all PowerGap.LocalRefine
import all PowerGap.LocalSum
import all PowerGap.LocalThin
import all PowerGap.LocalTransfer
import all PowerGap.PlaneActive
import all PowerGap.PlaneBlend
import all PowerGap.PlaneBounds
import all PowerGap.PlaneCommon
import all PowerGap.PlaneConjugates
import all PowerGap.PlaneCut
import all PowerGap.PlaneFine
import all PowerGap.PlaneInduction
import all PowerGap.PlaneLetters
import all PowerGap.PlanePolar
import all PowerGap.PlaneRestrictions
import all PowerGap.PlaneSeparate
import all PowerGap.PlaneSwitch
import all PowerGap.PlaneTrace
import all PowerGap.PlaneWords
import all PowerGap.ProbeAction
import all PowerGap.ProbeBlend
import all PowerGap.ProbeConjugacy
import all PowerGap.ProbeDetect
import all PowerGap.ProbeList
import all PowerGap.ProbeSave
import all PowerGap.ProbeSeed
import all PowerGap.ProbeStep
import all PowerGap.SummandActions
import all PowerGap.SummandAdjust
import all PowerGap.SummandAgreement
import all PowerGap.SummandAlphabet
import all PowerGap.SummandAxes
import all PowerGap.SummandBudget
import all PowerGap.SummandCells
import all PowerGap.SummandChoice
import all PowerGap.SummandChunks
import all PowerGap.SummandColumns
import all PowerGap.SummandConcentration
import all PowerGap.SummandConflict
import all PowerGap.SummandControl
import all PowerGap.SummandCore
import all PowerGap.SummandCorrection
import all PowerGap.SummandDouble
import all PowerGap.SummandEnvelope
import all PowerGap.SummandEstimates
import all PowerGap.SummandGram
import all PowerGap.SummandHigh
import all PowerGap.SummandInside
import all PowerGap.SummandLengths
import all PowerGap.SummandMass
import all PowerGap.SummandMean
import all PowerGap.SummandNoStart
import all PowerGap.SummandOverlap
import all PowerGap.SummandPack
import all PowerGap.SummandPairs
import all PowerGap.SummandParameters
import all PowerGap.SummandPayment
import all PowerGap.SummandPhase
import all PowerGap.SummandPinch
import all PowerGap.SummandPinches
import all PowerGap.SummandPolar
import all PowerGap.SummandPopulation
import all PowerGap.SummandReflections
import all PowerGap.SummandReturn
import all PowerGap.SummandScale
import all PowerGap.SummandScattered
import all PowerGap.SummandTotal
import all PowerGap.SummandTrace
import all PowerGap.SummandWindow
import all PowerGap.SummandWords
import all PowerGap.SpreadAmplify
import all PowerGap.SpreadAverage
import all PowerGap.SpreadCover
import all PowerGap.SpreadEnergy
import all PowerGap.SpreadJump
import all PowerGap.SpreadLaw
import all PowerGap.SpreadLength
import all PowerGap.SpreadLetters
import all PowerGap.SpreadMirror
import all PowerGap.SpreadMix
import all PowerGap.SpreadNumbers
import all PowerGap.SpreadPeak
import all PowerGap.SpreadReady
import all PowerGap.SpreadRecord
import all PowerGap.SpreadRestart
import all PowerGap.SpreadRise
import all PowerGap.SpreadSmooth
import all PowerGap.SpreadTight
import all PowerGap.PaymentChoices
import all PowerGap.PilotPrelude
import all PowerGap.PowerCorrelation
import all PowerGap.PowerSummands
import all PowerGap.WindowPayments
import all PowerGap.GatherPair
import all PowerGap.KernelBudget
import all PowerGap.KernelLeaf
import all PowerGap.KernelPrice
import all PowerGap.KernelScales
import all PowerGap.KernelTree
import all PowerGap.KernelUnion
import all PowerGap.MixedTurn
import all PowerGap.OrthogonalRows
import all PowerGap.ProbeCommutators
import all PowerGap.RectangularTensor
import all PowerGap.SmallAverageRows
import all PowerGap.SmallInitial
import all PowerGap.SparseMean
import all PowerGap.SparsePlane
import all PowerGap.SparseProjection
import all PowerGap.ActiveFamily
import all PowerGap.AtWindow
import all PowerGap.LineCompare
import all PowerGap.LineFit
import all PowerGap.LineScalar
import all PowerGap.LineSlice
import all PowerGap.LongerAdaptiveWord
import all PowerGap.LongerArcStep
import all PowerGap.LongerArcWindow
import all PowerGap.LongerBalancedAdjoint
import all PowerGap.LongerBalancedPieces
import all PowerGap.LongerBiasedWord
import all PowerGap.LongerCappedLoss
import all PowerGap.LongerCheapScreen
import all PowerGap.LongerChoice
import all PowerGap.LongerCircleKernel
import all PowerGap.LongerCoreCluster
import all PowerGap.LongerDesignAscent
import all PowerGap.LongerDiagonalNorm
import all PowerGap.LongerDiscAdvance
import all PowerGap.LongerDiscOrders
import all PowerGap.LongerDiscParseval
import all PowerGap.LongerDiscReturnTail
import all PowerGap.LongerDiscSlopes
import all PowerGap.LongerDisjointProduct
import all PowerGap.LongerEnergySpread
import all PowerGap.LongerFieldLine
import all PowerGap.LongerFieldReflection
import all PowerGap.LongerFieldSquareRecord
import all PowerGap.LongerFifthRemainder
import all PowerGap.LongerFittedScale
import all PowerGap.LongerFlatPair
import all PowerGap.LongerGaussianDeviation
import all PowerGap.LongerGramDisplacement
import all PowerGap.LongerGramTail
import all PowerGap.LongerGramTarget
import all PowerGap.LongerGramWeight
import all PowerGap.LongerIncidentPurity
import all PowerGap.LongerJoinedWeight
import all PowerGap.LongerKernelBase
import all PowerGap.LongerKernelCost
import all PowerGap.LongerLocalRigidity
import all PowerGap.LongerMaxPower
import all PowerGap.LongerMeanPenalty
import all PowerGap.LongerMeetingPairs
import all PowerGap.LongerMixedDiagonal
import all PowerGap.LongerMixedEntry
import all PowerGap.LongerOneInput
import all PowerGap.LongerOneRemoval
import all PowerGap.LongerOrbitExclusion
import all PowerGap.LongerOrderInterpolator
import all PowerGap.LongerPairBranch
import all PowerGap.LongerPairSmallCost
import all PowerGap.LongerPairedErrors
import all PowerGap.LongerPartOrbit
import all PowerGap.LongerPenaltyRotation
import all PowerGap.LongerPhaseCluster
import all PowerGap.LongerPowerFilter
import all PowerGap.LongerPrelude
import all PowerGap.LongerProjectionCapture
import all PowerGap.LongerRadiusVariation
import all PowerGap.LongerRayScore
import all PowerGap.LongerRealPhase
import all PowerGap.LongerRecord
import all PowerGap.LongerRectangularFactors
import all PowerGap.LongerRegroupSlot
import all PowerGap.LongerResponse
import all PowerGap.LongerRootAverage
import all PowerGap.LongerRotationMean
import all PowerGap.LongerSampleSelection
import all PowerGap.LongerScaledOverlap
import all PowerGap.LongerScaledRoom
import all PowerGap.LongerScreenTerm
import all PowerGap.LongerSelect
import all PowerGap.LongerShellCost
import all PowerGap.LongerSkewExpect
import all PowerGap.LongerStableSum
import all PowerGap.LongerStop
import all PowerGap.LongerSymmetricDegree
import all PowerGap.LongerTierFit
import all PowerGap.LongerTierSchedule
import all PowerGap.LongerTraceCost
import all PowerGap.LongerTransposeBlocks
import all PowerGap.LongerTripleTerms
import all PowerGap.LongerTurnTolerance
import all PowerGap.LongerTwoAscents
import all PowerGap.LongerWeakObstruction
import all PowerGap.LongerWeightedDerivative
import all PowerGap.LongerWidth
import all PowerGap.PowerClipped
import all PowerGap.PowerQuiet
import all PowerGap.SliceAdjoint
import all PowerGap.SliceAlign
import all PowerGap.SliceAverage
import all PowerGap.SliceBase
import all PowerGap.SliceBounds
import all PowerGap.SliceCap
import all PowerGap.SliceCommon
import all PowerGap.SliceComplex
import all PowerGap.SliceConflict
import all PowerGap.SliceConjugates
import all PowerGap.SliceControl
import all PowerGap.SliceDigits
import all PowerGap.SliceEntries
import all PowerGap.SliceExclusion
import all PowerGap.SliceFourth
import all PowerGap.SliceGram
import all PowerGap.SliceIteration
import all PowerGap.SliceJet
import all PowerGap.SliceLie
import all PowerGap.SliceLimit
import all PowerGap.SliceNormal
import all PowerGap.SliceOrbit
import all PowerGap.SlicePlane
import all PowerGap.SlicePlaneCut
import all PowerGap.SliceProjection
import all PowerGap.SlicePulse
import all PowerGap.SliceRigidity
import all PowerGap.SliceScale
import all PowerGap.SliceShift
import all PowerGap.SliceSlots
import all PowerGap.SliceSmoothCost
import all PowerGap.SliceSmoothing
import all PowerGap.SliceSupport
import all PowerGap.SliceTable
import all PowerGap.SliceTowers
import all PowerGap.SliceWindow
import all PowerGap.SliceWord
import all PowerGap.TermAdjust
import all PowerGap.TermAll
import all PowerGap.TermAllClose
import all PowerGap.TermAlphabet
import all PowerGap.TermBit
import all PowerGap.TermBoth
import all PowerGap.TermBundle
import all PowerGap.TermCentral
import all PowerGap.TermChain
import all PowerGap.TermChunks
import all PowerGap.TermClock
import all PowerGap.TermCorrect
import all PowerGap.TermCount
import all PowerGap.TermCross
import all PowerGap.TermEnd
import all PowerGap.TermFees
import all PowerGap.TermFill
import all PowerGap.TermFinish
import all PowerGap.TermFront
import all PowerGap.TermLabels
import all PowerGap.TermLift
import all PowerGap.TermLocal
import all PowerGap.TermLoop
import all PowerGap.TermMake
import all PowerGap.TermMass
import all PowerGap.TermMatch
import all PowerGap.TermOne
import all PowerGap.TermOrbit
import all PowerGap.TermOuter
import all PowerGap.TermPass
import all PowerGap.TermPay
import all PowerGap.TermPick
import all PowerGap.TermPlane
import all PowerGap.TermPrice
import all PowerGap.TermPriceAll
import all PowerGap.TermRadius
import all PowerGap.TermRange
import all PowerGap.TermReject
import all PowerGap.TermRelative
import all PowerGap.TermRest
import all PowerGap.TermRestricted
import all PowerGap.TermScalar
import all PowerGap.TermSeed
import all PowerGap.TermShift
import all PowerGap.TermShrink
import all PowerGap.TermSizes
import all PowerGap.TermTicks
import all PowerGap.TermTogether
import all PowerGap.TermTolls
import all PowerGap.TermTransfer
import all PowerGap.TermTurn
import all PowerGap.WindowCap
import all PowerGap.MediumAdaptiveWord
import all PowerGap.MediumArcStep
import all PowerGap.MediumArcWindow
import all PowerGap.MediumBalancedAdjoint
import all PowerGap.MediumBalancedPieces
import all PowerGap.MediumBiasedWord
import all PowerGap.MediumCappedLoss
import all PowerGap.MediumCheapScreen
import all PowerGap.MediumCircleKernel
import all PowerGap.MediumCoreCluster
import all PowerGap.MediumDesignAscent
import all PowerGap.MediumDiagonalNorm
import all PowerGap.MediumDiscAdvance
import all PowerGap.MediumDiscOrders
import all PowerGap.MediumDiscParseval
import all PowerGap.MediumDiscReturnTail
import all PowerGap.MediumDiscSlopes
import all PowerGap.MediumDisjointProduct
import all PowerGap.MediumEnergySpread
import all PowerGap.MediumFieldLine
import all PowerGap.MediumFieldReflection
import all PowerGap.MediumFieldSquareRecord
import all PowerGap.MediumFifthRemainder
import all PowerGap.MediumFittedScale
import all PowerGap.MediumFlatPair
import all PowerGap.MediumGaussianDeviation
import all PowerGap.MediumGramDisplacement
import all PowerGap.MediumGramTail
import all PowerGap.MediumGramTarget
import all PowerGap.MediumGramWeight
import all PowerGap.MediumIncidentPurity
import all PowerGap.MediumJoinedWeight
import all PowerGap.MediumKernelBase
import all PowerGap.MediumKernelCost
import all PowerGap.MediumLocalRigidity
import all PowerGap.MediumMaxPower
import all PowerGap.MediumMeanPenalty
import all PowerGap.MediumMeetingPairs
import all PowerGap.MediumMixedDiagonal
import all PowerGap.MediumMixedEntry
import all PowerGap.MediumOneInput
import all PowerGap.MediumOneRemoval
import all PowerGap.MediumOrbitExclusion
import all PowerGap.MediumOrderInterpolator
import all PowerGap.MediumPairBranch
import all PowerGap.MediumPairSmallCost
import all PowerGap.MediumPairedErrors
import all PowerGap.MediumPartOrbit
import all PowerGap.MediumPenaltyRotation
import all PowerGap.MediumPhaseCluster
import all PowerGap.MediumPowerFilter
import all PowerGap.MediumPrelude
import all PowerGap.MediumProjectionCapture
import all PowerGap.MediumRadiusVariation
import all PowerGap.MediumRayScore
import all PowerGap.MediumRealPhase
import all PowerGap.MediumRecord
import all PowerGap.MediumRectangularFactors
import all PowerGap.MediumRegroupSlot
import all PowerGap.MediumResponse
import all PowerGap.MediumRootAverage
import all PowerGap.MediumRotationMean
import all PowerGap.MediumSampleSelection
import all PowerGap.MediumScaledOverlap
import all PowerGap.MediumScaledRoom
import all PowerGap.MediumScreenTerm
import all PowerGap.MediumShellCost
import all PowerGap.MediumSkewExpect
import all PowerGap.MediumStableSum
import all PowerGap.MediumSymmetricDegree
import all PowerGap.MediumTierFit
import all PowerGap.MediumTierSchedule
import all PowerGap.MediumTraceCost
import all PowerGap.MediumTransposeBlocks
import all PowerGap.MediumTripleTerms
import all PowerGap.MediumTurnTolerance
import all PowerGap.MediumTwoAscents
import all PowerGap.MediumWeakObstruction
import all PowerGap.MediumWeightedDerivative
import all PowerGap.BridgeAdvance
import all PowerGap.BridgeCount
import all PowerGap.BridgeLength
import all PowerGap.BridgeMean
import all PowerGap.BridgeOrbit
import all PowerGap.BridgePair
import all PowerGap.BridgeRamsey
import all PowerGap.BridgeResonance
import all PowerGap.BridgeSecond
import all PowerGap.BridgeStart
import all PowerGap.BulkBudget
import all PowerGap.BulkCharge
import all PowerGap.BulkCompare
import all PowerGap.BulkCost
import all PowerGap.BulkCycle
import all PowerGap.BulkEnergy
import all PowerGap.BulkExcess
import all PowerGap.BulkGrid
import all PowerGap.BulkIndependent
import all PowerGap.BulkLens
import all PowerGap.BulkMass
import all PowerGap.BulkNear
import all PowerGap.BulkPieces
import all PowerGap.BulkPolar
import all PowerGap.BulkPositive
import all PowerGap.BulkScatter
import all PowerGap.BulkScattered
import all PowerGap.BulkSignal
import all PowerGap.BulkStrong
import all PowerGap.BulkUpper
import all PowerGap.ConvexAllowance
import all PowerGap.ConvexDescent
import all PowerGap.ConvexPacking
import all PowerGap.ConvexSelection
import all PowerGap.MeshMargin
import all PowerGap.MeshPacking
import all PowerGap.VariableRecords
import all PowerGap.ReserveExpansion
import all PowerGap.CapSpan
import all PowerGap.MidLongAdaptiveWord
import all PowerGap.MidLongArcStep
import all PowerGap.MidLongArcWindow
import all PowerGap.MidLongBalancedAdjoint
import all PowerGap.MidLongBalancedPieces
import all PowerGap.MidLongBiasedWord
import all PowerGap.MidLongCappedLoss
import all PowerGap.MidLongCheapScreen
import all PowerGap.MidLongChoice
import all PowerGap.MidLongCircleKernel
import all PowerGap.MidLongCoreCluster
import all PowerGap.MidLongDesignAscent
import all PowerGap.MidLongDiagonalNorm
import all PowerGap.MidLongDiscAdvance
import all PowerGap.MidLongDiscOrders
import all PowerGap.MidLongDiscParseval
import all PowerGap.MidLongDiscReturnTail
import all PowerGap.MidLongDiscSlopes
import all PowerGap.MidLongDisjointProduct
import all PowerGap.MidLongEnergySpread
import all PowerGap.MidLongFieldLine
import all PowerGap.MidLongFieldReflection
import all PowerGap.MidLongFieldSquareRecord
import all PowerGap.MidLongFifthRemainder
import all PowerGap.MidLongFittedScale
import all PowerGap.MidLongFlatPair
import all PowerGap.MidLongGaussianDeviation
import all PowerGap.MidLongGramDisplacement
import all PowerGap.MidLongGramTail
import all PowerGap.MidLongGramTarget
import all PowerGap.MidLongGramWeight
import all PowerGap.MidLongIncidentPurity
import all PowerGap.MidLongJoinedWeight
import all PowerGap.MidLongKernelBase
import all PowerGap.MidLongKernelCost
import all PowerGap.MidLongLocalRigidity
import all PowerGap.MidLongMaxPower
import all PowerGap.MidLongMeanPenalty
import all PowerGap.MidLongMeetingPairs
import all PowerGap.MidLongMixedDiagonal
import all PowerGap.MidLongMixedEntry
import all PowerGap.MidLongOneInput
import all PowerGap.MidLongOneRemoval
import all PowerGap.MidLongOrbitExclusion
import all PowerGap.MidLongOrderInterpolator
import all PowerGap.MidLongPairBranch
import all PowerGap.MidLongPairSmallCost
import all PowerGap.MidLongPairedErrors
import all PowerGap.MidLongPartOrbit
import all PowerGap.MidLongPenaltyRotation
import all PowerGap.MidLongPhaseCluster
import all PowerGap.MidLongPowerFilter
import all PowerGap.MidLongPrelude
import all PowerGap.MidLongProjectionCapture
import all PowerGap.MidLongRadiusVariation
import all PowerGap.MidLongRayScore
import all PowerGap.MidLongRealPhase
import all PowerGap.MidLongRecord
import all PowerGap.MidLongRectangularFactors
import all PowerGap.MidLongRegroupSlot
import all PowerGap.MidLongResponse
import all PowerGap.MidLongRootAverage
import all PowerGap.MidLongRotationMean
import all PowerGap.MidLongSampleSelection
import all PowerGap.MidLongScaledOverlap
import all PowerGap.MidLongScaledRoom
import all PowerGap.MidLongScreenTerm
import all PowerGap.MidLongSelect
import all PowerGap.MidLongShellCost
import all PowerGap.MidLongSkewExpect
import all PowerGap.MidLongStableSum
import all PowerGap.MidLongStop
import all PowerGap.MidLongSymmetricDegree
import all PowerGap.MidLongTierFit
import all PowerGap.MidLongTierSchedule
import all PowerGap.MidLongTraceCost
import all PowerGap.MidLongTransposeBlocks
import all PowerGap.MidLongTripleTerms
import all PowerGap.MidLongTurnTolerance
import all PowerGap.MidLongTwoAscents
import all PowerGap.MidLongWeakObstruction
import all PowerGap.MidLongWeightedDerivative
import all PowerGap.MidLongWidth
import all PowerGap.NestedDirect
import all PowerGap.NestedScale
import all PowerGap.ShorterAnchoredCover
import all PowerGap.ShorterArrayWords
import all PowerGap.ShorterConjugateMoments
import all PowerGap.ShorterDiagonalSum
import all PowerGap.ShorterDiscComplex
import all PowerGap.ShorterDiscRegular
import all PowerGap.ShorterDiscReturnStart
import all PowerGap.ShorterDiscShift
import all PowerGap.ShorterFibreScore
import all PowerGap.ShorterFieldColumn
import all PowerGap.ShorterFirstMoment
import all PowerGap.ShorterGaussianFour
import all PowerGap.ShorterGramBulk
import all PowerGap.ShorterGramCutoff
import all PowerGap.ShorterGramOptionTrace
import all PowerGap.ShorterGramTrace
import all PowerGap.ShorterGramVacant
import all PowerGap.ShorterJetRoom
import all PowerGap.ShorterJetSeparation
import all PowerGap.ShorterJoinedRule
import all PowerGap.ShorterJointCluster
import all PowerGap.ShorterKernelFlip
import all PowerGap.ShorterLocalLadder
import all PowerGap.ShorterNearScalar
import all PowerGap.ShorterOrbitExclusion
import all PowerGap.ShorterPairMass
import all PowerGap.ShorterPartialMotion
import all PowerGap.ShorterPilotAdaptiveWord
import all PowerGap.ShorterPilotArcStep
import all PowerGap.ShorterPilotArcWindow
import all PowerGap.ShorterPilotBalancedAdjoint
import all PowerGap.ShorterPilotBalancedPieces
import all PowerGap.ShorterPilotBiasedWord
import all PowerGap.ShorterPilotCappedLoss
import all PowerGap.ShorterPilotCheapScreen
import all PowerGap.ShorterPilotCircleKernel
import all PowerGap.ShorterPilotCoreCluster
import all PowerGap.ShorterPilotDesignAscent
import all PowerGap.ShorterPilotDiagonalNorm
import all PowerGap.ShorterPilotDiscAdvance
import all PowerGap.ShorterPilotDiscOrders
import all PowerGap.ShorterPilotDiscParseval
import all PowerGap.ShorterPilotDiscReturnTail
import all PowerGap.ShorterPilotDiscSlopes
import all PowerGap.ShorterPilotDisjointProduct
import all PowerGap.ShorterPilotEnergySpread
import all PowerGap.ShorterPilotFieldLine
import all PowerGap.ShorterPilotFieldReflection
import all PowerGap.ShorterPilotFieldSquareRecord
import all PowerGap.ShorterPilotFifthRemainder
import all PowerGap.ShorterPilotFittedScale
import all PowerGap.ShorterPilotFlatPair
import all PowerGap.ShorterPilotGaussianDeviation
import all PowerGap.ShorterPilotGramDisplacement
import all PowerGap.ShorterPilotGramTail
import all PowerGap.ShorterPilotGramTarget
import all PowerGap.ShorterPilotGramWeight
import all PowerGap.ShorterPilotIncidentPurity
import all PowerGap.ShorterPilotJoinedWeight
import all PowerGap.ShorterPilotKernelBase
import all PowerGap.ShorterPilotKernelCost
import all PowerGap.ShorterPilotLocalRigidity
import all PowerGap.ShorterPilotMaxPower
import all PowerGap.ShorterPilotMeanPenalty
import all PowerGap.ShorterPilotMeetingPairs
import all PowerGap.ShorterPilotMixedDiagonal
import all PowerGap.ShorterPilotMixedEntry
import all PowerGap.ShorterPilotOneInput
import all PowerGap.ShorterPilotOneRemoval
import all PowerGap.ShorterPilotOrderInterpolator
import all PowerGap.ShorterPilotPairBranch
import all PowerGap.ShorterPilotPairSmallCost
import all PowerGap.ShorterPilotPairedErrors
import all PowerGap.ShorterPilotPartOrbit
import all PowerGap.ShorterPilotPenaltyRotation
import all PowerGap.ShorterPilotPhaseCluster
import all PowerGap.ShorterPilotPowerFilter
import all PowerGap.ShorterPilotProjectionCapture
import all PowerGap.ShorterPilotRadiusVariation
import all PowerGap.ShorterPilotRayScore
import all PowerGap.ShorterPilotRealPhase
import all PowerGap.ShorterPilotRecord
import all PowerGap.ShorterPilotRectangularFactors
import all PowerGap.ShorterPilotRegroupSlot
import all PowerGap.ShorterPilotResponse
import all PowerGap.ShorterPilotRootAverage
import all PowerGap.ShorterPilotRotationMean
import all PowerGap.ShorterPilotSampleSelection
import all PowerGap.ShorterPilotScaledOverlap
import all PowerGap.ShorterPilotScaledRoom
import all PowerGap.ShorterPilotScreenTerm
import all PowerGap.ShorterPilotShellCost
import all PowerGap.ShorterPilotSkewExpect
import all PowerGap.ShorterPilotStableSum
import all PowerGap.ShorterPilotSymmetricDegree
import all PowerGap.ShorterPilotTierFit
import all PowerGap.ShorterPilotTierSchedule
import all PowerGap.ShorterPilotTraceCost
import all PowerGap.ShorterPilotTransposeBlocks
import all PowerGap.ShorterPilotTripleTerms
import all PowerGap.ShorterPilotTurnTolerance
import all PowerGap.ShorterPilotTwoAscents
import all PowerGap.ShorterPilotWeakObstruction
import all PowerGap.ShorterPilotWeightedDerivative
import all PowerGap.ShorterProjectedSkew
import all PowerGap.ShorterProjectionCapture
import all PowerGap.ShorterPulseCommutator
import all PowerGap.ShorterRadialField
import all PowerGap.ShorterRawFit
import all PowerGap.ShorterRayScore
import all PowerGap.ShorterRemovalBudget
import all PowerGap.ShorterScoreCost
import all PowerGap.ShorterScoreOdds
import all PowerGap.ShorterScoreRows
import all PowerGap.ShorterScreenRow
import all PowerGap.ShorterShieldedRule
import all PowerGap.ShorterSignedNoise
import all PowerGap.ShorterSlotTest
import all PowerGap.ShorterSpectralMinor
import all PowerGap.ShorterSphericalCode
import all PowerGap.ShorterSpreadRise
import all PowerGap.ShorterSteadyLedger
import all PowerGap.ShorterSymLaw
import all PowerGap.ShorterTierRemoval
import all PowerGap.ShorterTwiceInserts
import all PowerGap.ShorterTwoAscents
import all PowerGap.ShorterWalshFreeze
import all PowerGap.ShorterWalshTags
import all PowerGap.ShorterWordTest
import all PowerGap.DeepAdaptiveWord
import all PowerGap.DeepArcStep
import all PowerGap.DeepArcWindow
import all PowerGap.DeepBalancedAdjoint
import all PowerGap.DeepBalancedPieces
import all PowerGap.DeepBiasedWord
import all PowerGap.DeepCappedLoss
import all PowerGap.DeepCheapScreen
import all PowerGap.DeepCircleKernel
import all PowerGap.DeepCoreCluster
import all PowerGap.DeepDesignAscent
import all PowerGap.DeepDiagonalNorm
import all PowerGap.DeepDiscAdvance
import all PowerGap.DeepDiscOrders
import all PowerGap.DeepDiscParseval
import all PowerGap.DeepDiscReturnTail
import all PowerGap.DeepDiscSlopes
import all PowerGap.DeepDisjointProduct
import all PowerGap.DeepEnergySpread
import all PowerGap.DeepFieldLine
import all PowerGap.DeepFieldReflection
import all PowerGap.DeepFieldSquareRecord
import all PowerGap.DeepFifthRemainder
import all PowerGap.DeepFittedScale
import all PowerGap.DeepFlatPair
import all PowerGap.DeepGaussianDeviation
import all PowerGap.DeepGramDisplacement
import all PowerGap.DeepGramTail
import all PowerGap.DeepGramTarget
import all PowerGap.DeepGramWeight
import all PowerGap.DeepIncidentPurity
import all PowerGap.DeepJoinedWeight
import all PowerGap.DeepKernelBase
import all PowerGap.DeepKernelCost
import all PowerGap.DeepLocalRigidity
import all PowerGap.DeepMaxPower
import all PowerGap.DeepMeanPenalty
import all PowerGap.DeepMeetingPairs
import all PowerGap.DeepMixedDiagonal
import all PowerGap.DeepMixedEntry
import all PowerGap.DeepOneInput
import all PowerGap.DeepOneRemoval
import all PowerGap.DeepOrbitExclusion
import all PowerGap.DeepOrderInterpolator
import all PowerGap.DeepPairBranch
import all PowerGap.DeepPairSmallCost
import all PowerGap.DeepPairedErrors
import all PowerGap.DeepPartOrbit
import all PowerGap.DeepPenaltyRotation
import all PowerGap.DeepPhaseCluster
import all PowerGap.DeepPowerFilter
import all PowerGap.DeepPrelude
import all PowerGap.DeepProjectionCapture
import all PowerGap.DeepRadiusVariation
import all PowerGap.DeepRayScore
import all PowerGap.DeepRealPhase
import all PowerGap.DeepRecord
import all PowerGap.DeepRectangularFactors
import all PowerGap.DeepRegroupSlot
import all PowerGap.DeepResponse
import all PowerGap.DeepRootAverage
import all PowerGap.DeepRotationMean
import all PowerGap.DeepSampleSelection
import all PowerGap.DeepScaledOverlap
import all PowerGap.DeepScaledRoom
import all PowerGap.DeepScreenTerm
import all PowerGap.DeepSelect
import all PowerGap.DeepShellCost
import all PowerGap.DeepSkewExpect
import all PowerGap.DeepStableSum
import all PowerGap.DeepStop
import all PowerGap.DeepSymmetricDegree
import all PowerGap.DeepTierFit
import all PowerGap.DeepTierSchedule
import all PowerGap.DeepTraceCost
import all PowerGap.DeepTransposeBlocks
import all PowerGap.DeepTripleTerms
import all PowerGap.DeepTurnTolerance
import all PowerGap.DeepTwoAscents
import all PowerGap.DeepWeakObstruction
import all PowerGap.DeepWeightedDerivative
import all PowerGap.FineShadow
import all PowerGap.ShorterAbelianScale
import all PowerGap.ShorterAngleSeparation
import all PowerGap.ShorterArcRep
import all PowerGap.ShorterBulkCycle
import all PowerGap.ShorterCappedLoss
import all PowerGap.ShorterCircleDeficit
import all PowerGap.ShorterCoreTrace
import all PowerGap.ShorterCountingBlock
import all PowerGap.ShorterCovariance
import all PowerGap.ShorterCutSets
import all PowerGap.ShorterEndWeight
import all PowerGap.ShorterFourCap
import all PowerGap.ShorterKernelUnion
import all PowerGap.ShorterLocalChunkCell
import all PowerGap.ShorterLocalFitCount
import all PowerGap.ShorterLocalProbes
import all PowerGap.ShorterLongerAdaptiveWord
import all PowerGap.ShorterLongerArcStep
import all PowerGap.ShorterLongerArcWindow
import all PowerGap.ShorterLongerBalancedAdjoint
import all PowerGap.ShorterLongerBalancedPieces
import all PowerGap.ShorterLongerBiasedWord
import all PowerGap.ShorterLongerCappedLoss
import all PowerGap.ShorterLongerCheapScreen
import all PowerGap.ShorterLongerCircleKernel
import all PowerGap.ShorterLongerCoreCluster
import all PowerGap.ShorterLongerDesignAscent
import all PowerGap.ShorterLongerDiagonalNorm
import all PowerGap.ShorterLongerDiscAdvance
import all PowerGap.ShorterLongerDiscOrders
import all PowerGap.ShorterLongerDiscParseval
import all PowerGap.ShorterLongerDiscReturnTail
import all PowerGap.ShorterLongerDiscSlopes
import all PowerGap.ShorterLongerDisjointProduct
import all PowerGap.ShorterLongerEnergySpread
import all PowerGap.ShorterLongerFieldLine
import all PowerGap.ShorterLongerFieldReflection
import all PowerGap.ShorterLongerFieldSquareRecord
import all PowerGap.ShorterLongerFifthRemainder
import all PowerGap.ShorterLongerFittedScale
import all PowerGap.ShorterLongerFlatPair
import all PowerGap.ShorterLongerGaussianDeviation
import all PowerGap.ShorterLongerGramDisplacement
import all PowerGap.ShorterLongerGramTail
import all PowerGap.ShorterLongerGramTarget
import all PowerGap.ShorterLongerGramWeight
import all PowerGap.ShorterLongerIncidentPurity
import all PowerGap.ShorterLongerJoinedWeight
import all PowerGap.ShorterLongerKernelBase
import all PowerGap.ShorterLongerKernelCost
import all PowerGap.ShorterLongerLocalRigidity
import all PowerGap.ShorterLongerMaxPower
import all PowerGap.ShorterLongerMeanPenalty
import all PowerGap.ShorterLongerMeetingPairs
import all PowerGap.ShorterLongerMixedDiagonal
import all PowerGap.ShorterLongerMixedEntry
import all PowerGap.ShorterLongerOneInput
import all PowerGap.ShorterLongerOneRemoval
import all PowerGap.ShorterLongerOrbitExclusion
import all PowerGap.ShorterLongerOrderInterpolator
import all PowerGap.ShorterLongerPairBranch
import all PowerGap.ShorterLongerPairSmallCost
import all PowerGap.ShorterLongerPairedErrors
import all PowerGap.ShorterLongerPartOrbit
import all PowerGap.ShorterLongerPenaltyRotation
import all PowerGap.ShorterLongerPhaseCluster
import all PowerGap.ShorterLongerPowerFilter
import all PowerGap.ShorterLongerPrelude
import all PowerGap.ShorterLongerProjectionCapture
import all PowerGap.ShorterLongerRadiusVariation
import all PowerGap.ShorterLongerRayScore
import all PowerGap.ShorterLongerRealPhase
import all PowerGap.ShorterLongerRecord
import all PowerGap.ShorterLongerRectangularFactors
import all PowerGap.ShorterLongerRegroupSlot
import all PowerGap.ShorterLongerResponse
import all PowerGap.ShorterLongerRootAverage
import all PowerGap.ShorterLongerRotationMean
import all PowerGap.ShorterLongerSampleSelection
import all PowerGap.ShorterLongerScaledOverlap
import all PowerGap.ShorterLongerScaledRoom
import all PowerGap.ShorterLongerScreenTerm
import all PowerGap.ShorterLongerSelect
import all PowerGap.ShorterLongerShellCost
import all PowerGap.ShorterLongerSkewExpect
import all PowerGap.ShorterLongerStableSum
import all PowerGap.ShorterLongerStop
import all PowerGap.ShorterLongerSymmetricDegree
import all PowerGap.ShorterLongerTierFit
import all PowerGap.ShorterLongerTierSchedule
import all PowerGap.ShorterLongerTraceCost
import all PowerGap.ShorterLongerTransposeBlocks
import all PowerGap.ShorterLongerTripleTerms
import all PowerGap.ShorterLongerTurnTolerance
import all PowerGap.ShorterLongerTwoAscents
import all PowerGap.ShorterLongerWeakObstruction
import all PowerGap.ShorterLongerWeightedDerivative
import all PowerGap.ShorterLongerWidth
import all PowerGap.ShorterMatFrame
import all PowerGap.ShorterOrderInterpolator
import all PowerGap.ShorterOutputIntegral
import all PowerGap.ShorterPaddedEnergy
import all PowerGap.ShorterPaintEnergy
import all PowerGap.ShorterPhaseAverage
import all PowerGap.ShorterPlaneCommon
import all PowerGap.ShorterPowerSieve
import all PowerGap.ShorterQuadMean
import all PowerGap.ShorterRankBlock
import all PowerGap.ShorterSampleCost
import all PowerGap.ShorterSlotPairs
import all PowerGap.ShorterSlotQuadruples
import all PowerGap.ShorterSmallInitial
import all PowerGap.ShorterSparseProduct
import all PowerGap.ShorterSparseProjection
import all PowerGap.ShorterSummandActions
import all PowerGap.ShorterSymmetricDegree
import all PowerGap.ShorterTermPrice
import all PowerGap.ShorterWeakScale
import all PowerGap.MeshReopen
import all PowerGap.ShorterAdaptiveStop
import all PowerGap.ShorterArcPath
import all PowerGap.ShorterArcWindow
import all PowerGap.ShorterBridgeRamsey
import all PowerGap.ShorterCoreCover
import all PowerGap.ShorterFixedRange
import all PowerGap.ShorterGcdCost
import all PowerGap.ShorterOrbitRestart
import all PowerGap.ShorterPilotOrbitExclusion
import all PowerGap.ShorterRankUpgrade
import all PowerGap.ShorterRapidAdaptiveWord
import all PowerGap.ShorterRapidArcStep
import all PowerGap.ShorterRapidArcWindow
import all PowerGap.ShorterRapidBalancedAdjoint
import all PowerGap.ShorterRapidBalancedPieces
import all PowerGap.ShorterRapidBiasedWord
import all PowerGap.ShorterRapidCappedLoss
import all PowerGap.ShorterRapidCheapScreen
import all PowerGap.ShorterRapidCircleKernel
import all PowerGap.ShorterRapidCoreCluster
import all PowerGap.ShorterRapidDesignAscent
import all PowerGap.ShorterRapidDiagonalNorm
import all PowerGap.ShorterRapidDiscAdvance
import all PowerGap.ShorterRapidDiscOrders
import all PowerGap.ShorterRapidDiscParseval
import all PowerGap.ShorterRapidDiscReturnTail
import all PowerGap.ShorterRapidDiscSlopes
import all PowerGap.ShorterRapidDisjointProduct
import all PowerGap.ShorterRapidEnergySpread
import all PowerGap.ShorterRapidFieldLine
import all PowerGap.ShorterRapidFieldReflection
import all PowerGap.ShorterRapidFieldSquareRecord
import all PowerGap.ShorterRapidFifthRemainder
import all PowerGap.ShorterRapidFittedScale
import all PowerGap.ShorterRapidFlatPair
import all PowerGap.ShorterRapidGaussianDeviation
import all PowerGap.ShorterRapidGramDisplacement
import all PowerGap.ShorterRapidGramTail
import all PowerGap.ShorterRapidGramTarget
import all PowerGap.ShorterRapidGramWeight
import all PowerGap.ShorterRapidIncidentPurity
import all PowerGap.ShorterRapidJoinedWeight
import all PowerGap.ShorterRapidKernelBase
import all PowerGap.ShorterRapidKernelCost
import all PowerGap.ShorterRapidLocalRigidity
import all PowerGap.ShorterRapidMaxPower
import all PowerGap.ShorterRapidMeanPenalty
import all PowerGap.ShorterRapidMeetingPairs
import all PowerGap.ShorterRapidMixedDiagonal
import all PowerGap.ShorterRapidMixedEntry
import all PowerGap.ShorterRapidOneInput
import all PowerGap.ShorterRapidOneRemoval
import all PowerGap.ShorterRapidOrderInterpolator
import all PowerGap.ShorterRapidPairBranch
import all PowerGap.ShorterRapidPairSmallCost
import all PowerGap.ShorterRapidPairedErrors
import all PowerGap.ShorterRapidPartOrbit
import all PowerGap.ShorterRapidPenaltyRotation
import all PowerGap.ShorterRapidPhaseCluster
import all PowerGap.ShorterRapidPowerFilter
import all PowerGap.ShorterRapidPrelude
import all PowerGap.ShorterRapidProjectionCapture
import all PowerGap.ShorterRapidRadiusVariation
import all PowerGap.ShorterRapidRayScore
import all PowerGap.ShorterRapidRealPhase
import all PowerGap.ShorterRapidRecord
import all PowerGap.ShorterRapidRectangularFactors
import all PowerGap.ShorterRapidRegroupSlot
import all PowerGap.ShorterRapidResponse
import all PowerGap.ShorterRapidRootAverage
import all PowerGap.ShorterRapidRotationMean
import all PowerGap.ShorterRapidSampleSelection
import all PowerGap.ShorterRapidScaledOverlap
import all PowerGap.ShorterRapidScaledRoom
import all PowerGap.ShorterRapidScreenTerm
import all PowerGap.ShorterRapidShellCost
import all PowerGap.ShorterRapidSkewExpect
import all PowerGap.ShorterRapidStableSum
import all PowerGap.ShorterRapidSymmetricDegree
import all PowerGap.ShorterRapidTierFit
import all PowerGap.ShorterRapidTierSchedule
import all PowerGap.ShorterRapidTraceCost
import all PowerGap.ShorterRapidTransposeBlocks
import all PowerGap.ShorterRapidTripleTerms
import all PowerGap.ShorterRapidTurnTolerance
import all PowerGap.ShorterRapidTwoAscents
import all PowerGap.ShorterRapidWeakObstruction
import all PowerGap.ShorterRapidWeightedDerivative
import all PowerGap.ShorterRootBand
import all PowerGap.ShorterSliceConflict
import all PowerGap.ShorterSliceOrbit
import all PowerGap.ShorterSliceProjection
import all PowerGap.ShorterSquareCount
import all PowerGap.ShorterSummandEstimates
import all PowerGap.ShorterTermFinish
import all PowerGap.ShorterTermLabels
import all PowerGap.ShorterTermPriceAll
import all PowerGap.TraceBudget
import all PowerGap.FasterAbelianScale
import all PowerGap.FasterAdaptiveStop
import all PowerGap.FasterAnchoredCover
import all PowerGap.FasterAngleSeparation
import all PowerGap.FasterArcPath
import all PowerGap.FasterArcRep
import all PowerGap.FasterArcWindow
import all PowerGap.FasterArrayWords
import all PowerGap.FasterBridgeRamsey
import all PowerGap.FasterBulkCycle
import all PowerGap.FasterCappedLoss
import all PowerGap.FasterCircleDeficit
import all PowerGap.FasterConjugateMoments
import all PowerGap.FasterCoreCover
import all PowerGap.FasterCoreTrace
import all PowerGap.FasterCountingBlock
import all PowerGap.FasterCovariance
import all PowerGap.FasterCutSets
import all PowerGap.FasterDiagonalSum
import all PowerGap.FasterDiscComplex
import all PowerGap.FasterDiscRegular
import all PowerGap.FasterDiscReturnStart
import all PowerGap.FasterDiscShift
import all PowerGap.FasterEndWeight
import all PowerGap.FasterFibreScore
import all PowerGap.FasterFieldColumn
import all PowerGap.FasterFirstMoment
import all PowerGap.FasterFixedRange
import all PowerGap.FasterFourCap
import all PowerGap.FasterGaussianFour
import all PowerGap.FasterGcdCost
import all PowerGap.FasterGramBulk
import all PowerGap.FasterGramCutoff
import all PowerGap.FasterGramOptionTrace
import all PowerGap.FasterGramTrace
import all PowerGap.FasterGramVacant
import all PowerGap.FasterJetRoom
import all PowerGap.FasterJetSeparation
import all PowerGap.FasterJoinedRule
import all PowerGap.FasterJointCluster
import all PowerGap.FasterKernelFlip
import all PowerGap.FasterKernelUnion
import all PowerGap.FasterLocalChunkCell
import all PowerGap.FasterLocalFitCount
import all PowerGap.FasterLocalLadder
import all PowerGap.FasterLocalProbes
import all PowerGap.FasterLongerAdaptiveWord
import all PowerGap.FasterLongerArcStep
import all PowerGap.FasterLongerArcWindow
import all PowerGap.FasterLongerBalancedAdjoint
import all PowerGap.FasterLongerBalancedPieces
import all PowerGap.FasterLongerBiasedWord
import all PowerGap.FasterLongerCappedLoss
import all PowerGap.FasterLongerCheapScreen
import all PowerGap.FasterLongerCircleKernel
import all PowerGap.FasterLongerCoreCluster
import all PowerGap.FasterLongerDesignAscent
import all PowerGap.FasterLongerDiagonalNorm
import all PowerGap.FasterLongerDiscAdvance
import all PowerGap.FasterLongerDiscOrders
import all PowerGap.FasterLongerDiscParseval
import all PowerGap.FasterLongerDiscReturnTail
import all PowerGap.FasterLongerDiscSlopes
import all PowerGap.FasterLongerDisjointProduct
import all PowerGap.FasterLongerEnergySpread
import all PowerGap.FasterLongerFieldLine
import all PowerGap.FasterLongerFieldReflection
import all PowerGap.FasterLongerFieldSquareRecord
import all PowerGap.FasterLongerFifthRemainder
import all PowerGap.FasterLongerFittedScale
import all PowerGap.FasterLongerFlatPair
import all PowerGap.FasterLongerGaussianDeviation
import all PowerGap.FasterLongerGramDisplacement
import all PowerGap.FasterLongerGramTail
import all PowerGap.FasterLongerGramTarget
import all PowerGap.FasterLongerGramWeight
import all PowerGap.FasterLongerIncidentPurity
import all PowerGap.FasterLongerJoinedWeight
import all PowerGap.FasterLongerKernelBase
import all PowerGap.FasterLongerKernelCost
import all PowerGap.FasterLongerLocalRigidity
import all PowerGap.FasterLongerMaxPower
import all PowerGap.FasterLongerMeanPenalty
import all PowerGap.FasterLongerMeetingPairs
import all PowerGap.FasterLongerMixedDiagonal
import all PowerGap.FasterLongerMixedEntry
import all PowerGap.FasterLongerOneInput
import all PowerGap.FasterLongerOneRemoval
import all PowerGap.FasterLongerOrbitExclusion
import all PowerGap.FasterLongerOrderInterpolator
import all PowerGap.FasterLongerPairBranch
import all PowerGap.FasterLongerPairSmallCost
import all PowerGap.FasterLongerPairedErrors
import all PowerGap.FasterLongerPartOrbit
import all PowerGap.FasterLongerPenaltyRotation
import all PowerGap.FasterLongerPhaseCluster
import all PowerGap.FasterLongerPowerFilter
import all PowerGap.FasterLongerPrelude
import all PowerGap.FasterLongerProjectionCapture
import all PowerGap.FasterLongerRadiusVariation
import all PowerGap.FasterLongerRayScore
import all PowerGap.FasterLongerRealPhase
import all PowerGap.FasterLongerRecord
import all PowerGap.FasterLongerRectangularFactors
import all PowerGap.FasterLongerRegroupSlot
import all PowerGap.FasterLongerResponse
import all PowerGap.FasterLongerRootAverage
import all PowerGap.FasterLongerRotationMean
import all PowerGap.FasterLongerSampleSelection
import all PowerGap.FasterLongerScaledOverlap
import all PowerGap.FasterLongerScaledRoom
import all PowerGap.FasterLongerScreenTerm
import all PowerGap.FasterLongerSelect
import all PowerGap.FasterLongerShellCost
import all PowerGap.FasterLongerSkewExpect
import all PowerGap.FasterLongerStableSum
import all PowerGap.FasterLongerStop
import all PowerGap.FasterLongerSymmetricDegree
import all PowerGap.FasterLongerTierFit
import all PowerGap.FasterLongerTierSchedule
import all PowerGap.FasterLongerTraceCost
import all PowerGap.FasterLongerTransposeBlocks
import all PowerGap.FasterLongerTripleTerms
import all PowerGap.FasterLongerTurnTolerance
import all PowerGap.FasterLongerTwoAscents
import all PowerGap.FasterLongerWeakObstruction
import all PowerGap.FasterLongerWeightedDerivative
import all PowerGap.FasterLongerWidth
import all PowerGap.FasterMatFrame
import all PowerGap.FasterNearScalar
import all PowerGap.FasterOrbitExclusion
import all PowerGap.FasterOrbitRestart
import all PowerGap.FasterOrderInterpolator
import all PowerGap.FasterOutputIntegral
import all PowerGap.FasterPaddedEnergy
import all PowerGap.FasterPaintEnergy
import all PowerGap.FasterPairMass
import all PowerGap.FasterPartialMotion
import all PowerGap.FasterPhaseAverage
import all PowerGap.FasterPilotAdaptiveWord
import all PowerGap.FasterPilotArcStep
import all PowerGap.FasterPilotArcWindow
import all PowerGap.FasterPilotBalancedAdjoint
import all PowerGap.FasterPilotBalancedPieces
import all PowerGap.FasterPilotBiasedWord
import all PowerGap.FasterPilotCappedLoss
import all PowerGap.FasterPilotCheapScreen
import all PowerGap.FasterPilotCircleKernel
import all PowerGap.FasterPilotCoreCluster
import all PowerGap.FasterPilotDesignAscent
import all PowerGap.FasterPilotDiagonalNorm
import all PowerGap.FasterPilotDiscAdvance
import all PowerGap.FasterPilotDiscOrders
import all PowerGap.FasterPilotDiscParseval
import all PowerGap.FasterPilotDiscReturnTail
import all PowerGap.FasterPilotDiscSlopes
import all PowerGap.FasterPilotDisjointProduct
import all PowerGap.FasterPilotEnergySpread
import all PowerGap.FasterPilotFieldLine
import all PowerGap.FasterPilotFieldReflection
import all PowerGap.FasterPilotFieldSquareRecord
import all PowerGap.FasterPilotFifthRemainder
import all PowerGap.FasterPilotFittedScale
import all PowerGap.FasterPilotFlatPair
import all PowerGap.FasterPilotGaussianDeviation
import all PowerGap.FasterPilotGramDisplacement
import all PowerGap.FasterPilotGramTail
import all PowerGap.FasterPilotGramTarget
import all PowerGap.FasterPilotGramWeight
import all PowerGap.FasterPilotIncidentPurity
import all PowerGap.FasterPilotJoinedWeight
import all PowerGap.FasterPilotKernelBase
import all PowerGap.FasterPilotKernelCost
import all PowerGap.FasterPilotLocalRigidity
import all PowerGap.FasterPilotMaxPower
import all PowerGap.FasterPilotMeanPenalty
import all PowerGap.FasterPilotMeetingPairs
import all PowerGap.FasterPilotMixedDiagonal
import all PowerGap.FasterPilotMixedEntry
import all PowerGap.FasterPilotOneInput
import all PowerGap.FasterPilotOneRemoval
import all PowerGap.FasterPilotOrbitExclusion
import all PowerGap.FasterPilotOrderInterpolator
import all PowerGap.FasterPilotPairBranch
import all PowerGap.FasterPilotPairSmallCost
import all PowerGap.FasterPilotPairedErrors
import all PowerGap.FasterPilotPartOrbit
import all PowerGap.FasterPilotPenaltyRotation
import all PowerGap.FasterPilotPhaseCluster
import all PowerGap.FasterPilotPowerFilter
import all PowerGap.FasterPilotProjectionCapture
import all PowerGap.FasterPilotRadiusVariation
import all PowerGap.FasterPilotRayScore
import all PowerGap.FasterPilotRealPhase
import all PowerGap.FasterPilotRecord
import all PowerGap.FasterPilotRectangularFactors
import all PowerGap.FasterPilotRegroupSlot
import all PowerGap.FasterPilotResponse
import all PowerGap.FasterPilotRootAverage
import all PowerGap.FasterPilotRotationMean
import all PowerGap.FasterPilotSampleSelection
import all PowerGap.FasterPilotScaledOverlap
import all PowerGap.FasterPilotScaledRoom
import all PowerGap.FasterPilotScreenTerm
import all PowerGap.FasterPilotShellCost
import all PowerGap.FasterPilotSkewExpect
import all PowerGap.FasterPilotStableSum
import all PowerGap.FasterPilotSymmetricDegree
import all PowerGap.FasterPilotTierFit
import all PowerGap.FasterPilotTierSchedule
import all PowerGap.FasterPilotTraceCost
import all PowerGap.FasterPilotTransposeBlocks
import all PowerGap.FasterPilotTripleTerms
import all PowerGap.FasterPilotTurnTolerance
import all PowerGap.FasterPilotTwoAscents
import all PowerGap.FasterPilotWeakObstruction
import all PowerGap.FasterPilotWeightedDerivative
import all PowerGap.FasterPlaneCommon
import all PowerGap.FasterPowerSieve
import all PowerGap.FasterProjectedSkew
import all PowerGap.FasterProjectionCapture
import all PowerGap.FasterPulseCommutator
import all PowerGap.FasterQuadMean
import all PowerGap.FasterRadialField
import all PowerGap.FasterRankBlock
import all PowerGap.FasterRankUpgrade
import all PowerGap.FasterRapidAdaptiveWord
import all PowerGap.FasterRapidArcStep
import all PowerGap.FasterRapidArcWindow
import all PowerGap.FasterRapidBalancedAdjoint
import all PowerGap.FasterRapidBalancedPieces
import all PowerGap.FasterRapidBiasedWord
import all PowerGap.FasterRapidCappedLoss
import all PowerGap.FasterRapidCheapScreen
import all PowerGap.FasterRapidCircleKernel
import all PowerGap.FasterRapidCoreCluster
import all PowerGap.FasterRapidDesignAscent
import all PowerGap.FasterRapidDiagonalNorm
import all PowerGap.FasterRapidDiscAdvance
import all PowerGap.FasterRapidDiscOrders
import all PowerGap.FasterRapidDiscParseval
import all PowerGap.FasterRapidDiscReturnTail
import all PowerGap.FasterRapidDiscSlopes
import all PowerGap.FasterRapidDisjointProduct
import all PowerGap.FasterRapidEnergySpread
import all PowerGap.FasterRapidFieldLine
import all PowerGap.FasterRapidFieldReflection
import all PowerGap.FasterRapidFieldSquareRecord
import all PowerGap.FasterRapidFifthRemainder
import all PowerGap.FasterRapidFittedScale
import all PowerGap.FasterRapidFlatPair
import all PowerGap.FasterRapidGaussianDeviation
import all PowerGap.FasterRapidGramDisplacement
import all PowerGap.FasterRapidGramTail
import all PowerGap.FasterRapidGramTarget
import all PowerGap.FasterRapidGramWeight
import all PowerGap.FasterRapidIncidentPurity
import all PowerGap.FasterRapidJoinedWeight
import all PowerGap.FasterRapidKernelBase
import all PowerGap.FasterRapidKernelCost
import all PowerGap.FasterRapidLocalRigidity
import all PowerGap.FasterRapidMaxPower
import all PowerGap.FasterRapidMeanPenalty
import all PowerGap.FasterRapidMeetingPairs
import all PowerGap.FasterRapidMixedDiagonal
import all PowerGap.FasterRapidMixedEntry
import all PowerGap.FasterRapidOneInput
import all PowerGap.FasterRapidOneRemoval
import all PowerGap.FasterRapidOrderInterpolator
import all PowerGap.FasterRapidPairBranch
import all PowerGap.FasterRapidPairSmallCost
import all PowerGap.FasterRapidPairedErrors
import all PowerGap.FasterRapidPartOrbit
import all PowerGap.FasterRapidPenaltyRotation
import all PowerGap.FasterRapidPhaseCluster
import all PowerGap.FasterRapidPowerFilter
import all PowerGap.FasterRapidPrelude
import all PowerGap.FasterRapidProjectionCapture
import all PowerGap.FasterRapidRadiusVariation
import all PowerGap.FasterRapidRayScore
import all PowerGap.FasterRapidRealPhase
import all PowerGap.FasterRapidRecord
import all PowerGap.FasterRapidRectangularFactors
import all PowerGap.FasterRapidRegroupSlot
import all PowerGap.FasterRapidResponse
import all PowerGap.FasterRapidRootAverage
import all PowerGap.FasterRapidRotationMean
import all PowerGap.FasterRapidSampleSelection
import all PowerGap.FasterRapidScaledOverlap
import all PowerGap.FasterRapidScaledRoom
import all PowerGap.FasterRapidScreenTerm
import all PowerGap.FasterRapidShellCost
import all PowerGap.FasterRapidSkewExpect
import all PowerGap.FasterRapidStableSum
import all PowerGap.FasterRapidSymmetricDegree
import all PowerGap.FasterRapidTierFit
import all PowerGap.FasterRapidTierSchedule
import all PowerGap.FasterRapidTraceCost
import all PowerGap.FasterRapidTransposeBlocks
import all PowerGap.FasterRapidTripleTerms
import all PowerGap.FasterRapidTurnTolerance
import all PowerGap.FasterRapidTwoAscents
import all PowerGap.FasterRapidWeakObstruction
import all PowerGap.FasterRapidWeightedDerivative
import all PowerGap.FasterRawFit
import all PowerGap.FasterRayScore
import all PowerGap.FasterRemovalBudget
import all PowerGap.FasterRootBand
import all PowerGap.FasterSampleCost
import all PowerGap.FasterScoreCost
import all PowerGap.FasterScoreOdds
import all PowerGap.FasterScoreRows
import all PowerGap.FasterScreenRow
import all PowerGap.FasterShieldedRule
import all PowerGap.FasterSignedNoise
import all PowerGap.FasterSliceConflict
import all PowerGap.FasterSliceOrbit
import all PowerGap.FasterSliceProjection
import all PowerGap.FasterSlotPairs
import all PowerGap.FasterSlotQuadruples
import all PowerGap.FasterSlotTest
import all PowerGap.FasterSmallInitial
import all PowerGap.FasterSparseProduct
import all PowerGap.FasterSparseProjection
import all PowerGap.FasterSpectralMinor
import all PowerGap.FasterSphericalCode
import all PowerGap.FasterSpreadRise
import all PowerGap.FasterSquareCount
import all PowerGap.FasterSteadyLedger
import all PowerGap.FasterSummandActions
import all PowerGap.FasterSummandEstimates
import all PowerGap.FasterSymLaw
import all PowerGap.FasterSymmetricDegree
import all PowerGap.FasterTermFinish
import all PowerGap.FasterTermLabels
import all PowerGap.FasterTermPrice
import all PowerGap.FasterTermPriceAll
import all PowerGap.FasterTierRemoval
import all PowerGap.FasterTwiceInserts
import all PowerGap.FasterTwoAscents
import all PowerGap.FasterWalshFreeze
import all PowerGap.FasterWalshTags
import all PowerGap.FasterWeakScale
import all PowerGap.FasterWordTest
import all PowerGap.MidDeepAdaptiveWord
import all PowerGap.MidDeepArcStep
import all PowerGap.MidDeepArcWindow
import all PowerGap.MidDeepBalancedAdjoint
import all PowerGap.MidDeepBalancedPieces
import all PowerGap.MidDeepBiasedWord
import all PowerGap.MidDeepCappedLoss
import all PowerGap.MidDeepCheapScreen
import all PowerGap.MidDeepCircleKernel
import all PowerGap.MidDeepCoreCluster
import all PowerGap.MidDeepDesignAscent
import all PowerGap.MidDeepDiagonalNorm
import all PowerGap.MidDeepDiscAdvance
import all PowerGap.MidDeepDiscOrders
import all PowerGap.MidDeepDiscParseval
import all PowerGap.MidDeepDiscReturnTail
import all PowerGap.MidDeepDiscSlopes
import all PowerGap.MidDeepDisjointProduct
import all PowerGap.MidDeepEnergySpread
import all PowerGap.MidDeepFieldLine
import all PowerGap.MidDeepFieldReflection
import all PowerGap.MidDeepFieldSquareRecord
import all PowerGap.MidDeepFifthRemainder
import all PowerGap.MidDeepFittedScale
import all PowerGap.MidDeepFlatPair
import all PowerGap.MidDeepGaussianDeviation
import all PowerGap.MidDeepGramDisplacement
import all PowerGap.MidDeepGramTail
import all PowerGap.MidDeepGramTarget
import all PowerGap.MidDeepGramWeight
import all PowerGap.MidDeepIncidentPurity
import all PowerGap.MidDeepJoinedWeight
import all PowerGap.MidDeepKernelBase
import all PowerGap.MidDeepKernelCost
import all PowerGap.MidDeepLocalRigidity
import all PowerGap.MidDeepMaxPower
import all PowerGap.MidDeepMeanPenalty
import all PowerGap.MidDeepMeetingPairs
import all PowerGap.MidDeepMixedDiagonal
import all PowerGap.MidDeepMixedEntry
import all PowerGap.MidDeepOneInput
import all PowerGap.MidDeepOneRemoval
import all PowerGap.MidDeepOrbitExclusion
import all PowerGap.MidDeepOrderInterpolator
import all PowerGap.MidDeepPairBranch
import all PowerGap.MidDeepPairSmallCost
import all PowerGap.MidDeepPairedErrors
import all PowerGap.MidDeepPartOrbit
import all PowerGap.MidDeepPenaltyRotation
import all PowerGap.MidDeepPhaseCluster
import all PowerGap.MidDeepPowerFilter
import all PowerGap.MidDeepPrelude
import all PowerGap.MidDeepProjectionCapture
import all PowerGap.MidDeepRadiusVariation
import all PowerGap.MidDeepRayScore
import all PowerGap.MidDeepRealPhase
import all PowerGap.MidDeepRecord
import all PowerGap.MidDeepRectangularFactors
import all PowerGap.MidDeepRegroupSlot
import all PowerGap.MidDeepResponse
import all PowerGap.MidDeepRootAverage
import all PowerGap.MidDeepRotationMean
import all PowerGap.MidDeepSampleSelection
import all PowerGap.MidDeepScaledOverlap
import all PowerGap.MidDeepScaledRoom
import all PowerGap.MidDeepScreenTerm
import all PowerGap.MidDeepSelect
import all PowerGap.MidDeepShellCost
import all PowerGap.MidDeepSkewExpect
import all PowerGap.MidDeepStableSum
import all PowerGap.MidDeepStop
import all PowerGap.MidDeepSymmetricDegree
import all PowerGap.MidDeepTierFit
import all PowerGap.MidDeepTierSchedule
import all PowerGap.MidDeepTraceCost
import all PowerGap.MidDeepTransposeBlocks
import all PowerGap.MidDeepTripleTerms
import all PowerGap.MidDeepTurnTolerance
import all PowerGap.MidDeepTwoAscents
import all PowerGap.MidDeepWeakObstruction
import all PowerGap.MidDeepWeightedDerivative
import all PowerGap.SwiftScale
import all PowerGap.ClosingAbelianScale
import all PowerGap.ClosingAdaptiveStop
import all PowerGap.ClosingAnchoredCover
import all PowerGap.ClosingAngleSeparation
import all PowerGap.ClosingArcPath
import all PowerGap.ClosingArcRep
import all PowerGap.ClosingArcWindow
import all PowerGap.ClosingArrayWords
import all PowerGap.ClosingBridgeRamsey
import all PowerGap.ClosingBulkCycle
import all PowerGap.ClosingCappedLoss
import all PowerGap.ClosingCircleDeficit
import all PowerGap.ClosingConjugateMoments
import all PowerGap.ClosingCoreCover
import all PowerGap.ClosingCoreTrace
import all PowerGap.ClosingCountingBlock
import all PowerGap.ClosingCovariance
import all PowerGap.ClosingCutSets
import all PowerGap.ClosingDiagonalSum
import all PowerGap.ClosingDiscComplex
import all PowerGap.ClosingDiscRegular
import all PowerGap.ClosingDiscReturnStart
import all PowerGap.ClosingDiscShift
import all PowerGap.ClosingEndWeight
import all PowerGap.ClosingFibreScore
import all PowerGap.ClosingFieldColumn
import all PowerGap.ClosingFirstMoment
import all PowerGap.ClosingFixedRange
import all PowerGap.ClosingFourCap
import all PowerGap.ClosingGaussianFour
import all PowerGap.ClosingGcdCost
import all PowerGap.ClosingGramBulk
import all PowerGap.ClosingGramCutoff
import all PowerGap.ClosingGramOptionTrace
import all PowerGap.ClosingGramTrace
import all PowerGap.ClosingGramVacant
import all PowerGap.ClosingJetRoom
import all PowerGap.ClosingJetSeparation
import all PowerGap.ClosingJoinedRule
import all PowerGap.ClosingJointCluster
import all PowerGap.ClosingKernelFlip
import all PowerGap.ClosingKernelUnion
import all PowerGap.ClosingLocalChunkCell
import all PowerGap.ClosingLocalFitCount
import all PowerGap.ClosingLocalLadder
import all PowerGap.ClosingLocalProbes
import all PowerGap.ClosingLongerAdaptiveWord
import all PowerGap.ClosingLongerArcStep
import all PowerGap.ClosingLongerArcWindow
import all PowerGap.ClosingLongerBalancedAdjoint
import all PowerGap.ClosingLongerBalancedPieces
import all PowerGap.ClosingLongerBiasedWord
import all PowerGap.ClosingLongerCappedLoss
import all PowerGap.ClosingLongerCheapScreen
import all PowerGap.ClosingLongerCircleKernel
import all PowerGap.ClosingLongerCoreCluster
import all PowerGap.ClosingLongerDesignAscent
import all PowerGap.ClosingLongerDiagonalNorm
import all PowerGap.ClosingLongerDiscAdvance
import all PowerGap.ClosingLongerDiscOrders
import all PowerGap.ClosingLongerDiscParseval
import all PowerGap.ClosingLongerDiscReturnTail
import all PowerGap.ClosingLongerDiscSlopes
import all PowerGap.ClosingLongerDisjointProduct
import all PowerGap.ClosingLongerEnergySpread
import all PowerGap.ClosingLongerFieldLine
import all PowerGap.ClosingLongerFieldReflection
import all PowerGap.ClosingLongerFieldSquareRecord
import all PowerGap.ClosingLongerFifthRemainder
import all PowerGap.ClosingLongerFittedScale
import all PowerGap.ClosingLongerFlatPair
import all PowerGap.ClosingLongerGaussianDeviation
import all PowerGap.ClosingLongerGramDisplacement
import all PowerGap.ClosingLongerGramTail
import all PowerGap.ClosingLongerGramTarget
import all PowerGap.ClosingLongerGramWeight
import all PowerGap.ClosingLongerIncidentPurity
import all PowerGap.ClosingLongerJoinedWeight
import all PowerGap.ClosingLongerKernelBase
import all PowerGap.ClosingLongerKernelCost
import all PowerGap.ClosingLongerLocalRigidity
import all PowerGap.ClosingLongerMaxPower
import all PowerGap.ClosingLongerMeanPenalty
import all PowerGap.ClosingLongerMeetingPairs
import all PowerGap.ClosingLongerMixedDiagonal
import all PowerGap.ClosingLongerMixedEntry
import all PowerGap.ClosingLongerOneInput
import all PowerGap.ClosingLongerOneRemoval
import all PowerGap.ClosingLongerOrbitExclusion
import all PowerGap.ClosingLongerOrderInterpolator
import all PowerGap.ClosingLongerPairBranch
import all PowerGap.ClosingLongerPairSmallCost
import all PowerGap.ClosingLongerPairedErrors
import all PowerGap.ClosingLongerPartOrbit
import all PowerGap.ClosingLongerPenaltyRotation
import all PowerGap.ClosingLongerPhaseCluster
import all PowerGap.ClosingLongerPowerFilter
import all PowerGap.ClosingLongerPrelude
import all PowerGap.ClosingLongerProjectionCapture
import all PowerGap.ClosingLongerRadiusVariation
import all PowerGap.ClosingLongerRayScore
import all PowerGap.ClosingLongerRealPhase
import all PowerGap.ClosingLongerRecord
import all PowerGap.ClosingLongerRectangularFactors
import all PowerGap.ClosingLongerRegroupSlot
import all PowerGap.ClosingLongerResponse
import all PowerGap.ClosingLongerRootAverage
import all PowerGap.ClosingLongerRotationMean
import all PowerGap.ClosingLongerSampleSelection
import all PowerGap.ClosingLongerScaledOverlap
import all PowerGap.ClosingLongerScaledRoom
import all PowerGap.ClosingLongerScreenTerm
import all PowerGap.ClosingLongerSelect
import all PowerGap.ClosingLongerShellCost
import all PowerGap.ClosingLongerSkewExpect
import all PowerGap.ClosingLongerStableSum
import all PowerGap.ClosingLongerStop
import all PowerGap.ClosingLongerSymmetricDegree
import all PowerGap.ClosingLongerTierFit
import all PowerGap.ClosingLongerTierSchedule
import all PowerGap.ClosingLongerTraceCost
import all PowerGap.ClosingLongerTransposeBlocks
import all PowerGap.ClosingLongerTripleTerms
import all PowerGap.ClosingLongerTurnTolerance
import all PowerGap.ClosingLongerTwoAscents
import all PowerGap.ClosingLongerWeakObstruction
import all PowerGap.ClosingLongerWeightedDerivative
import all PowerGap.ClosingLongerWidth
import all PowerGap.ClosingMatFrame
import all PowerGap.ClosingNearScalar
import all PowerGap.ClosingOrbitExclusion
import all PowerGap.ClosingOrbitRestart
import all PowerGap.ClosingOrderInterpolator
import all PowerGap.ClosingOutputIntegral
import all PowerGap.ClosingPaddedEnergy
import all PowerGap.ClosingPaintEnergy
import all PowerGap.ClosingPairMass
import all PowerGap.ClosingPartialMotion
import all PowerGap.ClosingPhaseAverage
import all PowerGap.ClosingPilotAdaptiveWord
import all PowerGap.ClosingPilotArcStep
import all PowerGap.ClosingPilotArcWindow
import all PowerGap.ClosingPilotBalancedAdjoint
import all PowerGap.ClosingPilotBalancedPieces
import all PowerGap.ClosingPilotBiasedWord
import all PowerGap.ClosingPilotCappedLoss
import all PowerGap.ClosingPilotCheapScreen
import all PowerGap.ClosingPilotCircleKernel
import all PowerGap.ClosingPilotCoreCluster
import all PowerGap.ClosingPilotDesignAscent
import all PowerGap.ClosingPilotDiagonalNorm
import all PowerGap.ClosingPilotDiscAdvance
import all PowerGap.ClosingPilotDiscOrders
import all PowerGap.ClosingPilotDiscParseval
import all PowerGap.ClosingPilotDiscReturnTail
import all PowerGap.ClosingPilotDiscSlopes
import all PowerGap.ClosingPilotDisjointProduct
import all PowerGap.ClosingPilotEnergySpread
import all PowerGap.ClosingPilotFieldLine
import all PowerGap.ClosingPilotFieldReflection
import all PowerGap.ClosingPilotFieldSquareRecord
import all PowerGap.ClosingPilotFifthRemainder
import all PowerGap.ClosingPilotFittedScale
import all PowerGap.ClosingPilotFlatPair
import all PowerGap.ClosingPilotGaussianDeviation
import all PowerGap.ClosingPilotGramDisplacement
import all PowerGap.ClosingPilotGramTail
import all PowerGap.ClosingPilotGramTarget
import all PowerGap.ClosingPilotGramWeight
import all PowerGap.ClosingPilotIncidentPurity
import all PowerGap.ClosingPilotJoinedWeight
import all PowerGap.ClosingPilotKernelBase
import all PowerGap.ClosingPilotKernelCost
import all PowerGap.ClosingPilotLocalRigidity
import all PowerGap.ClosingPilotMaxPower
import all PowerGap.ClosingPilotMeanPenalty
import all PowerGap.ClosingPilotMeetingPairs
import all PowerGap.ClosingPilotMixedDiagonal
import all PowerGap.ClosingPilotMixedEntry
import all PowerGap.ClosingPilotOneInput
import all PowerGap.ClosingPilotOneRemoval
import all PowerGap.ClosingPilotOrbitExclusion
import all PowerGap.ClosingPilotOrderInterpolator
import all PowerGap.ClosingPilotPairBranch
import all PowerGap.ClosingPilotPairSmallCost
import all PowerGap.ClosingPilotPairedErrors
import all PowerGap.ClosingPilotPartOrbit
import all PowerGap.ClosingPilotPenaltyRotation
import all PowerGap.ClosingPilotPhaseCluster
import all PowerGap.ClosingPilotPowerFilter
import all PowerGap.ClosingPilotProjectionCapture
import all PowerGap.ClosingPilotRadiusVariation
import all PowerGap.ClosingPilotRayScore
import all PowerGap.ClosingPilotRealPhase
import all PowerGap.ClosingPilotRecord
import all PowerGap.ClosingPilotRectangularFactors
import all PowerGap.ClosingPilotRegroupSlot
import all PowerGap.ClosingPilotResponse
import all PowerGap.ClosingPilotRootAverage
import all PowerGap.ClosingPilotRotationMean
import all PowerGap.ClosingPilotSampleSelection
import all PowerGap.ClosingPilotScaledOverlap
import all PowerGap.ClosingPilotScaledRoom
import all PowerGap.ClosingPilotScreenTerm
import all PowerGap.ClosingPilotShellCost
import all PowerGap.ClosingPilotSkewExpect
import all PowerGap.ClosingPilotStableSum
import all PowerGap.ClosingPilotSymmetricDegree
import all PowerGap.ClosingPilotTierFit
import all PowerGap.ClosingPilotTierSchedule
import all PowerGap.ClosingPilotTraceCost
import all PowerGap.ClosingPilotTransposeBlocks
import all PowerGap.ClosingPilotTripleTerms
import all PowerGap.ClosingPilotTurnTolerance
import all PowerGap.ClosingPilotTwoAscents
import all PowerGap.ClosingPilotWeakObstruction
import all PowerGap.ClosingPilotWeightedDerivative
import all PowerGap.ClosingPlaneCommon
import all PowerGap.ClosingPowerSieve
import all PowerGap.ClosingProjectedSkew
import all PowerGap.ClosingProjectionCapture
import all PowerGap.ClosingPulseCommutator
import all PowerGap.ClosingQuadMean
import all PowerGap.ClosingRadialField
import all PowerGap.ClosingRankBlock
import all PowerGap.ClosingRankUpgrade
import all PowerGap.ClosingRapidAdaptiveWord
import all PowerGap.ClosingRapidArcStep
import all PowerGap.ClosingRapidArcWindow
import all PowerGap.ClosingRapidBalancedAdjoint
import all PowerGap.ClosingRapidBalancedPieces
import all PowerGap.ClosingRapidBiasedWord
import all PowerGap.ClosingRapidCappedLoss
import all PowerGap.ClosingRapidCheapScreen
import all PowerGap.ClosingRapidCircleKernel
import all PowerGap.ClosingRapidCoreCluster
import all PowerGap.ClosingRapidDesignAscent
import all PowerGap.ClosingRapidDiagonalNorm
import all PowerGap.ClosingRapidDiscAdvance
import all PowerGap.ClosingRapidDiscOrders
import all PowerGap.ClosingRapidDiscParseval
import all PowerGap.ClosingRapidDiscReturnTail
import all PowerGap.ClosingRapidDiscSlopes
import all PowerGap.ClosingRapidDisjointProduct
import all PowerGap.ClosingRapidEnergySpread
import all PowerGap.ClosingRapidFieldLine
import all PowerGap.ClosingRapidFieldReflection
import all PowerGap.ClosingRapidFieldSquareRecord
import all PowerGap.ClosingRapidFifthRemainder
import all PowerGap.ClosingRapidFittedScale
import all PowerGap.ClosingRapidFlatPair
import all PowerGap.ClosingRapidGaussianDeviation
import all PowerGap.ClosingRapidGramDisplacement
import all PowerGap.ClosingRapidGramTail
import all PowerGap.ClosingRapidGramTarget
import all PowerGap.ClosingRapidGramWeight
import all PowerGap.ClosingRapidIncidentPurity
import all PowerGap.ClosingRapidJoinedWeight
import all PowerGap.ClosingRapidKernelBase
import all PowerGap.ClosingRapidKernelCost
import all PowerGap.ClosingRapidLocalRigidity
import all PowerGap.ClosingRapidMaxPower
import all PowerGap.ClosingRapidMeanPenalty
import all PowerGap.ClosingRapidMeetingPairs
import all PowerGap.ClosingRapidMixedDiagonal
import all PowerGap.ClosingRapidMixedEntry
import all PowerGap.ClosingRapidOneInput
import all PowerGap.ClosingRapidOneRemoval
import all PowerGap.ClosingRapidOrderInterpolator
import all PowerGap.ClosingRapidPairBranch
import all PowerGap.ClosingRapidPairSmallCost
import all PowerGap.ClosingRapidPairedErrors
import all PowerGap.ClosingRapidPartOrbit
import all PowerGap.ClosingRapidPenaltyRotation
import all PowerGap.ClosingRapidPhaseCluster
import all PowerGap.ClosingRapidPowerFilter
import all PowerGap.ClosingRapidPrelude
import all PowerGap.ClosingRapidProjectionCapture
import all PowerGap.ClosingRapidRadiusVariation
import all PowerGap.ClosingRapidRayScore
import all PowerGap.ClosingRapidRealPhase
import all PowerGap.ClosingRapidRecord
import all PowerGap.ClosingRapidRectangularFactors
import all PowerGap.ClosingRapidRegroupSlot
import all PowerGap.ClosingRapidResponse
import all PowerGap.ClosingRapidRootAverage
import all PowerGap.ClosingRapidRotationMean
import all PowerGap.ClosingRapidSampleSelection
import all PowerGap.ClosingRapidScaledOverlap
import all PowerGap.ClosingRapidScaledRoom
import all PowerGap.ClosingRapidScreenTerm
import all PowerGap.ClosingRapidShellCost
import all PowerGap.ClosingRapidSkewExpect
import all PowerGap.ClosingRapidStableSum
import all PowerGap.ClosingRapidSymmetricDegree
import all PowerGap.ClosingRapidTierFit
import all PowerGap.ClosingRapidTierSchedule
import all PowerGap.ClosingRapidTraceCost
import all PowerGap.ClosingRapidTransposeBlocks
import all PowerGap.ClosingRapidTripleTerms
import all PowerGap.ClosingRapidTurnTolerance
import all PowerGap.ClosingRapidTwoAscents
import all PowerGap.ClosingRapidWeakObstruction
import all PowerGap.ClosingRapidWeightedDerivative
import all PowerGap.ClosingRawFit
import all PowerGap.ClosingRayScore
import all PowerGap.ClosingRemovalBudget
import all PowerGap.ClosingRootBand
import all PowerGap.ClosingSampleCost
import all PowerGap.ClosingScoreCost
import all PowerGap.ClosingScoreOdds
import all PowerGap.ClosingScoreRows
import all PowerGap.ClosingScreenRow
import all PowerGap.ClosingShieldedRule
import all PowerGap.ClosingSignedNoise
import all PowerGap.ClosingSliceConflict
import all PowerGap.ClosingSliceOrbit
import all PowerGap.ClosingSliceProjection
import all PowerGap.ClosingSlotPairs
import all PowerGap.ClosingSlotQuadruples
import all PowerGap.ClosingSlotTest
import all PowerGap.ClosingSmallInitial
import all PowerGap.ClosingSparseProduct
import all PowerGap.ClosingSparseProjection
import all PowerGap.ClosingSpectralMinor
import all PowerGap.ClosingSphericalCode
import all PowerGap.ClosingSpreadRise
import all PowerGap.ClosingSquareCount
import all PowerGap.ClosingSteadyLedger
import all PowerGap.ClosingSummandActions
import all PowerGap.ClosingSummandEstimates
import all PowerGap.ClosingSymLaw
import all PowerGap.ClosingSymmetricDegree
import all PowerGap.ClosingTermFinish
import all PowerGap.ClosingTermLabels
import all PowerGap.ClosingTermPrice
import all PowerGap.ClosingTermPriceAll
import all PowerGap.ClosingTierRemoval
import all PowerGap.ClosingTwiceInserts
import all PowerGap.ClosingTwoAscents
import all PowerGap.ClosingWalshFreeze
import all PowerGap.ClosingWalshTags
import all PowerGap.ClosingWeakScale
import all PowerGap.ClosingWordTest
import all PowerGap.LowDeepAdaptiveWord
import all PowerGap.LowDeepArcStep
import all PowerGap.LowDeepArcWindow
import all PowerGap.LowDeepBalancedAdjoint
import all PowerGap.LowDeepBalancedPieces
import all PowerGap.LowDeepBiasedWord
import all PowerGap.LowDeepCappedLoss
import all PowerGap.LowDeepCheapScreen
import all PowerGap.LowDeepCircleKernel
import all PowerGap.LowDeepCoreCluster
import all PowerGap.LowDeepDesignAscent
import all PowerGap.LowDeepDiagonalNorm
import all PowerGap.LowDeepDiscAdvance
import all PowerGap.LowDeepDiscOrders
import all PowerGap.LowDeepDiscParseval
import all PowerGap.LowDeepDiscReturnTail
import all PowerGap.LowDeepDiscSlopes
import all PowerGap.LowDeepDisjointProduct
import all PowerGap.LowDeepEnergySpread
import all PowerGap.LowDeepFieldLine
import all PowerGap.LowDeepFieldReflection
import all PowerGap.LowDeepFieldSquareRecord
import all PowerGap.LowDeepFifthRemainder
import all PowerGap.LowDeepFittedScale
import all PowerGap.LowDeepFlatPair
import all PowerGap.LowDeepGaussianDeviation
import all PowerGap.LowDeepGramDisplacement
import all PowerGap.LowDeepGramTail
import all PowerGap.LowDeepGramTarget
import all PowerGap.LowDeepGramWeight
import all PowerGap.LowDeepIncidentPurity
import all PowerGap.LowDeepJoinedWeight
import all PowerGap.LowDeepKernelBase
import all PowerGap.LowDeepKernelCost
import all PowerGap.LowDeepLocalRigidity
import all PowerGap.LowDeepMaxPower
import all PowerGap.LowDeepMeanPenalty
import all PowerGap.LowDeepMeetingPairs
import all PowerGap.LowDeepMixedDiagonal
import all PowerGap.LowDeepMixedEntry
import all PowerGap.LowDeepOneInput
import all PowerGap.LowDeepOneRemoval
import all PowerGap.LowDeepOrbitExclusion
import all PowerGap.LowDeepOrderInterpolator
import all PowerGap.LowDeepPairBranch
import all PowerGap.LowDeepPairSmallCost
import all PowerGap.LowDeepPairedErrors
import all PowerGap.LowDeepPartOrbit
import all PowerGap.LowDeepPenaltyRotation
import all PowerGap.LowDeepPhaseCluster
import all PowerGap.LowDeepPowerFilter
import all PowerGap.LowDeepPrelude
import all PowerGap.LowDeepProjectionCapture
import all PowerGap.LowDeepRadiusVariation
import all PowerGap.LowDeepRayScore
import all PowerGap.LowDeepRealPhase
import all PowerGap.LowDeepRecord
import all PowerGap.LowDeepRectangularFactors
import all PowerGap.LowDeepRegroupSlot
import all PowerGap.LowDeepResponse
import all PowerGap.LowDeepRootAverage
import all PowerGap.LowDeepRotationMean
import all PowerGap.LowDeepSampleSelection
import all PowerGap.LowDeepScaledOverlap
import all PowerGap.LowDeepScaledRoom
import all PowerGap.LowDeepScreenTerm
import all PowerGap.LowDeepSelect
import all PowerGap.LowDeepShellCost
import all PowerGap.LowDeepSkewExpect
import all PowerGap.LowDeepStableSum
import all PowerGap.LowDeepStop
import all PowerGap.LowDeepSymmetricDegree
import all PowerGap.LowDeepTierFit
import all PowerGap.LowDeepTierSchedule
import all PowerGap.LowDeepTraceCost
import all PowerGap.LowDeepTransposeBlocks
import all PowerGap.LowDeepTripleTerms
import all PowerGap.LowDeepTurnTolerance
import all PowerGap.LowDeepTwoAscents
import all PowerGap.LowDeepWeakObstruction
import all PowerGap.LowDeepWeightedDerivative
import all PowerGap.LowLongAdaptiveWord
import all PowerGap.LowLongArcStep
import all PowerGap.LowLongArcWindow
import all PowerGap.LowLongBalancedAdjoint
import all PowerGap.LowLongBalancedPieces
import all PowerGap.LowLongBiasedWord
import all PowerGap.LowLongCappedLoss
import all PowerGap.LowLongCheapScreen
import all PowerGap.LowLongChoice
import all PowerGap.LowLongCircleKernel
import all PowerGap.LowLongCoreCluster
import all PowerGap.LowLongDesignAscent
import all PowerGap.LowLongDiagonalNorm
import all PowerGap.LowLongDiscAdvance
import all PowerGap.LowLongDiscOrders
import all PowerGap.LowLongDiscParseval
import all PowerGap.LowLongDiscReturnTail
import all PowerGap.LowLongDiscSlopes
import all PowerGap.LowLongDisjointProduct
import all PowerGap.LowLongEnergySpread
import all PowerGap.LowLongFieldLine
import all PowerGap.LowLongFieldReflection
import all PowerGap.LowLongFieldSquareRecord
import all PowerGap.LowLongFifthRemainder
import all PowerGap.LowLongFittedScale
import all PowerGap.LowLongFlatPair
import all PowerGap.LowLongGaussianDeviation
import all PowerGap.LowLongGramDisplacement
import all PowerGap.LowLongGramTail
import all PowerGap.LowLongGramTarget
import all PowerGap.LowLongGramWeight
import all PowerGap.LowLongIncidentPurity
import all PowerGap.LowLongJoinedWeight
import all PowerGap.LowLongKernelBase
import all PowerGap.LowLongKernelCost
import all PowerGap.LowLongLocalRigidity
import all PowerGap.LowLongMaxPower
import all PowerGap.LowLongMeanPenalty
import all PowerGap.LowLongMeetingPairs
import all PowerGap.LowLongMixedDiagonal
import all PowerGap.LowLongMixedEntry
import all PowerGap.LowLongOneInput
import all PowerGap.LowLongOneRemoval
import all PowerGap.LowLongOrbitExclusion
import all PowerGap.LowLongOrderInterpolator
import all PowerGap.LowLongPairBranch
import all PowerGap.LowLongPairSmallCost
import all PowerGap.LowLongPairedErrors
import all PowerGap.LowLongPartOrbit
import all PowerGap.LowLongPenaltyRotation
import all PowerGap.LowLongPhaseCluster
import all PowerGap.LowLongPowerFilter
import all PowerGap.LowLongPrelude
import all PowerGap.LowLongProjectionCapture
import all PowerGap.LowLongRadiusVariation
import all PowerGap.LowLongRayScore
import all PowerGap.LowLongRealPhase
import all PowerGap.LowLongRecord
import all PowerGap.LowLongRectangularFactors
import all PowerGap.LowLongRegroupSlot
import all PowerGap.LowLongResponse
import all PowerGap.LowLongRootAverage
import all PowerGap.LowLongRotationMean
import all PowerGap.LowLongSampleSelection
import all PowerGap.LowLongScaledOverlap
import all PowerGap.LowLongScaledRoom
import all PowerGap.LowLongScreenTerm
import all PowerGap.LowLongSelect
import all PowerGap.LowLongShellCost
import all PowerGap.LowLongSkewExpect
import all PowerGap.LowLongStableSum
import all PowerGap.LowLongStop
import all PowerGap.LowLongSymmetricDegree
import all PowerGap.LowLongTierFit
import all PowerGap.LowLongTierSchedule
import all PowerGap.LowLongTraceCost
import all PowerGap.LowLongTransposeBlocks
import all PowerGap.LowLongTripleTerms
import all PowerGap.LowLongTurnTolerance
import all PowerGap.LowLongTwoAscents
import all PowerGap.LowLongWeakObstruction
import all PowerGap.LowLongWeightedDerivative
import all PowerGap.LowLongWidth
import all PowerGap.PaceAbelianScale
import all PowerGap.PaceAdaptiveStop
import all PowerGap.PaceAnchoredCover
import all PowerGap.PaceAngleSeparation
import all PowerGap.PaceArcPath
import all PowerGap.PaceArcRep
import all PowerGap.PaceArcWindow
import all PowerGap.PaceArrayWords
import all PowerGap.PaceBridgeRamsey
import all PowerGap.PaceBulkCycle
import all PowerGap.PaceCappedLoss
import all PowerGap.PaceCircleDeficit
import all PowerGap.PaceConjugateMoments
import all PowerGap.PaceCoreCover
import all PowerGap.PaceCoreTrace
import all PowerGap.PaceCountingBlock
import all PowerGap.PaceCovariance
import all PowerGap.PaceCutSets
import all PowerGap.PaceDiagonalSum
import all PowerGap.PaceDiscComplex
import all PowerGap.PaceDiscRegular
import all PowerGap.PaceDiscReturnStart
import all PowerGap.PaceDiscShift
import all PowerGap.PaceEndWeight
import all PowerGap.PaceFibreScore
import all PowerGap.PaceFieldColumn
import all PowerGap.PaceFirstMoment
import all PowerGap.PaceFixedRange
import all PowerGap.PaceFourCap
import all PowerGap.PaceGaussianFour
import all PowerGap.PaceGcdCost
import all PowerGap.PaceGramBulk
import all PowerGap.PaceGramCutoff
import all PowerGap.PaceGramOptionTrace
import all PowerGap.PaceGramTrace
import all PowerGap.PaceGramVacant
import all PowerGap.PaceJetRoom
import all PowerGap.PaceJetSeparation
import all PowerGap.PaceJoinedRule
import all PowerGap.PaceJointCluster
import all PowerGap.PaceKernelFlip
import all PowerGap.PaceKernelUnion
import all PowerGap.PaceLocalChunkCell
import all PowerGap.PaceLocalFitCount
import all PowerGap.PaceLocalLadder
import all PowerGap.PaceLocalProbes
import all PowerGap.PaceLongerAdaptiveWord
import all PowerGap.PaceLongerArcStep
import all PowerGap.PaceLongerArcWindow
import all PowerGap.PaceLongerBalancedAdjoint
import all PowerGap.PaceLongerBalancedPieces
import all PowerGap.PaceLongerBiasedWord
import all PowerGap.PaceLongerCappedLoss
import all PowerGap.PaceLongerCheapScreen
import all PowerGap.PaceLongerCircleKernel
import all PowerGap.PaceLongerCoreCluster
import all PowerGap.PaceLongerDesignAscent
import all PowerGap.PaceLongerDiagonalNorm
import all PowerGap.PaceLongerDiscAdvance
import all PowerGap.PaceLongerDiscOrders
import all PowerGap.PaceLongerDiscParseval
import all PowerGap.PaceLongerDiscReturnTail
import all PowerGap.PaceLongerDiscSlopes
import all PowerGap.PaceLongerDisjointProduct
import all PowerGap.PaceLongerEnergySpread
import all PowerGap.PaceLongerFieldLine
import all PowerGap.PaceLongerFieldReflection
import all PowerGap.PaceLongerFieldSquareRecord
import all PowerGap.PaceLongerFifthRemainder
import all PowerGap.PaceLongerFittedScale
import all PowerGap.PaceLongerFlatPair
import all PowerGap.PaceLongerGaussianDeviation
import all PowerGap.PaceLongerGramDisplacement
import all PowerGap.PaceLongerGramTail
import all PowerGap.PaceLongerGramTarget
import all PowerGap.PaceLongerGramWeight
import all PowerGap.PaceLongerIncidentPurity
import all PowerGap.PaceLongerJoinedWeight
import all PowerGap.PaceLongerKernelBase
import all PowerGap.PaceLongerKernelCost
import all PowerGap.PaceLongerLocalRigidity
import all PowerGap.PaceLongerMaxPower
import all PowerGap.PaceLongerMeanPenalty
import all PowerGap.PaceLongerMeetingPairs
import all PowerGap.PaceLongerMixedDiagonal
import all PowerGap.PaceLongerMixedEntry
import all PowerGap.PaceLongerOneInput
import all PowerGap.PaceLongerOneRemoval
import all PowerGap.PaceLongerOrbitExclusion
import all PowerGap.PaceLongerOrderInterpolator
import all PowerGap.PaceLongerPairBranch
import all PowerGap.PaceLongerPairSmallCost
import all PowerGap.PaceLongerPairedErrors
import all PowerGap.PaceLongerPartOrbit
import all PowerGap.PaceLongerPenaltyRotation
import all PowerGap.PaceLongerPhaseCluster
import all PowerGap.PaceLongerPowerFilter
import all PowerGap.PaceLongerPrelude
import all PowerGap.PaceLongerProjectionCapture
import all PowerGap.PaceLongerRadiusVariation
import all PowerGap.PaceLongerRayScore
import all PowerGap.PaceLongerRealPhase
import all PowerGap.PaceLongerRecord
import all PowerGap.PaceLongerRectangularFactors
import all PowerGap.PaceLongerRegroupSlot
import all PowerGap.PaceLongerResponse
import all PowerGap.PaceLongerRootAverage
import all PowerGap.PaceLongerRotationMean
import all PowerGap.PaceLongerSampleSelection
import all PowerGap.PaceLongerScaledOverlap
import all PowerGap.PaceLongerScaledRoom
import all PowerGap.PaceLongerScreenTerm
import all PowerGap.PaceLongerSelect
import all PowerGap.PaceLongerShellCost
import all PowerGap.PaceLongerSkewExpect
import all PowerGap.PaceLongerStableSum
import all PowerGap.PaceLongerStop
import all PowerGap.PaceLongerSymmetricDegree
import all PowerGap.PaceLongerTierFit
import all PowerGap.PaceLongerTierSchedule
import all PowerGap.PaceLongerTraceCost
import all PowerGap.PaceLongerTransposeBlocks
import all PowerGap.PaceLongerTripleTerms
import all PowerGap.PaceLongerTurnTolerance
import all PowerGap.PaceLongerTwoAscents
import all PowerGap.PaceLongerWeakObstruction
import all PowerGap.PaceLongerWeightedDerivative
import all PowerGap.PaceLongerWidth
import all PowerGap.PaceMatFrame
import all PowerGap.PaceNearScalar
import all PowerGap.PaceOrbitExclusion
import all PowerGap.PaceOrbitRestart
import all PowerGap.PaceOrderInterpolator
import all PowerGap.PaceOutputIntegral
import all PowerGap.PacePaddedEnergy
import all PowerGap.PacePaintEnergy
import all PowerGap.PacePairMass
import all PowerGap.PacePartialMotion
import all PowerGap.PacePhaseAverage
import all PowerGap.PacePilotAdaptiveWord
import all PowerGap.PacePilotArcStep
import all PowerGap.PacePilotArcWindow
import all PowerGap.PacePilotBalancedAdjoint
import all PowerGap.PacePilotBalancedPieces
import all PowerGap.PacePilotBiasedWord
import all PowerGap.PacePilotCappedLoss
import all PowerGap.PacePilotCheapScreen
import all PowerGap.PacePilotCircleKernel
import all PowerGap.PacePilotCoreCluster
import all PowerGap.PacePilotDesignAscent
import all PowerGap.PacePilotDiagonalNorm
import all PowerGap.PacePilotDiscAdvance
import all PowerGap.PacePilotDiscOrders
import all PowerGap.PacePilotDiscParseval
import all PowerGap.PacePilotDiscReturnTail
import all PowerGap.PacePilotDiscSlopes
import all PowerGap.PacePilotDisjointProduct
import all PowerGap.PacePilotEnergySpread
import all PowerGap.PacePilotFieldLine
import all PowerGap.PacePilotFieldReflection
import all PowerGap.PacePilotFieldSquareRecord
import all PowerGap.PacePilotFifthRemainder
import all PowerGap.PacePilotFittedScale
import all PowerGap.PacePilotFlatPair
import all PowerGap.PacePilotGaussianDeviation
import all PowerGap.PacePilotGramDisplacement
import all PowerGap.PacePilotGramTail
import all PowerGap.PacePilotGramTarget
import all PowerGap.PacePilotGramWeight
import all PowerGap.PacePilotIncidentPurity
import all PowerGap.PacePilotJoinedWeight
import all PowerGap.PacePilotKernelBase
import all PowerGap.PacePilotKernelCost
import all PowerGap.PacePilotLocalRigidity
import all PowerGap.PacePilotMaxPower
import all PowerGap.PacePilotMeanPenalty
import all PowerGap.PacePilotMeetingPairs
import all PowerGap.PacePilotMixedDiagonal
import all PowerGap.PacePilotMixedEntry
import all PowerGap.PacePilotOneInput
import all PowerGap.PacePilotOneRemoval
import all PowerGap.PacePilotOrbitExclusion
import all PowerGap.PacePilotOrderInterpolator
import all PowerGap.PacePilotPairBranch
import all PowerGap.PacePilotPairSmallCost
import all PowerGap.PacePilotPairedErrors
import all PowerGap.PacePilotPartOrbit
import all PowerGap.PacePilotPenaltyRotation
import all PowerGap.PacePilotPhaseCluster
import all PowerGap.PacePilotPowerFilter
import all PowerGap.PacePilotProjectionCapture
import all PowerGap.PacePilotRadiusVariation
import all PowerGap.PacePilotRayScore
import all PowerGap.PacePilotRealPhase
import all PowerGap.PacePilotRecord
import all PowerGap.PacePilotRectangularFactors
import all PowerGap.PacePilotRegroupSlot
import all PowerGap.PacePilotResponse
import all PowerGap.PacePilotRootAverage
import all PowerGap.PacePilotRotationMean
import all PowerGap.PacePilotSampleSelection
import all PowerGap.PacePilotScaledOverlap
import all PowerGap.PacePilotScaledRoom
import all PowerGap.PacePilotScreenTerm
import all PowerGap.PacePilotShellCost
import all PowerGap.PacePilotSkewExpect
import all PowerGap.PacePilotStableSum
import all PowerGap.PacePilotSymmetricDegree
import all PowerGap.PacePilotTierFit
import all PowerGap.PacePilotTierSchedule
import all PowerGap.PacePilotTraceCost
import all PowerGap.PacePilotTransposeBlocks
import all PowerGap.PacePilotTripleTerms
import all PowerGap.PacePilotTurnTolerance
import all PowerGap.PacePilotTwoAscents
import all PowerGap.PacePilotWeakObstruction
import all PowerGap.PacePilotWeightedDerivative
import all PowerGap.PacePlaneCommon
import all PowerGap.PacePowerSieve
import all PowerGap.PaceProjectedSkew
import all PowerGap.PaceProjectionCapture
import all PowerGap.PacePulseCommutator
import all PowerGap.PaceQuadMean
import all PowerGap.PaceRadialField
import all PowerGap.PaceRankBlock
import all PowerGap.PaceRankUpgrade
import all PowerGap.PaceRapidAdaptiveWord
import all PowerGap.PaceRapidArcStep
import all PowerGap.PaceRapidArcWindow
import all PowerGap.PaceRapidBalancedAdjoint
import all PowerGap.PaceRapidBalancedPieces
import all PowerGap.PaceRapidBiasedWord
import all PowerGap.PaceRapidCappedLoss
import all PowerGap.PaceRapidCheapScreen
import all PowerGap.PaceRapidCircleKernel
import all PowerGap.PaceRapidCoreCluster
import all PowerGap.PaceRapidDesignAscent
import all PowerGap.PaceRapidDiagonalNorm
import all PowerGap.PaceRapidDiscAdvance
import all PowerGap.PaceRapidDiscOrders
import all PowerGap.PaceRapidDiscParseval
import all PowerGap.PaceRapidDiscReturnTail
import all PowerGap.PaceRapidDiscSlopes
import all PowerGap.PaceRapidDisjointProduct
import all PowerGap.PaceRapidEnergySpread
import all PowerGap.PaceRapidFieldLine
import all PowerGap.PaceRapidFieldReflection
import all PowerGap.PaceRapidFieldSquareRecord
import all PowerGap.PaceRapidFifthRemainder
import all PowerGap.PaceRapidFittedScale
import all PowerGap.PaceRapidFlatPair
import all PowerGap.PaceRapidGaussianDeviation
import all PowerGap.PaceRapidGramDisplacement
import all PowerGap.PaceRapidGramTail
import all PowerGap.PaceRapidGramTarget
import all PowerGap.PaceRapidGramWeight
import all PowerGap.PaceRapidIncidentPurity
import all PowerGap.PaceRapidJoinedWeight
import all PowerGap.PaceRapidKernelBase
import all PowerGap.PaceRapidKernelCost
import all PowerGap.PaceRapidLocalRigidity
import all PowerGap.PaceRapidMaxPower
import all PowerGap.PaceRapidMeanPenalty
import all PowerGap.PaceRapidMeetingPairs
import all PowerGap.PaceRapidMixedDiagonal
import all PowerGap.PaceRapidMixedEntry
import all PowerGap.PaceRapidOneInput
import all PowerGap.PaceRapidOneRemoval
import all PowerGap.PaceRapidOrderInterpolator
import all PowerGap.PaceRapidPairBranch
import all PowerGap.PaceRapidPairSmallCost
import all PowerGap.PaceRapidPairedErrors
import all PowerGap.PaceRapidPartOrbit
import all PowerGap.PaceRapidPenaltyRotation
import all PowerGap.PaceRapidPhaseCluster
import all PowerGap.PaceRapidPowerFilter
import all PowerGap.PaceRapidPrelude
import all PowerGap.PaceRapidProjectionCapture
import all PowerGap.PaceRapidRadiusVariation
import all PowerGap.PaceRapidRayScore
import all PowerGap.PaceRapidRealPhase
import all PowerGap.PaceRapidRecord
import all PowerGap.PaceRapidRectangularFactors
import all PowerGap.PaceRapidRegroupSlot
import all PowerGap.PaceRapidResponse
import all PowerGap.PaceRapidRootAverage
import all PowerGap.PaceRapidRotationMean
import all PowerGap.PaceRapidSampleSelection
import all PowerGap.PaceRapidScaledOverlap
import all PowerGap.PaceRapidScaledRoom
import all PowerGap.PaceRapidScreenTerm
import all PowerGap.PaceRapidShellCost
import all PowerGap.PaceRapidSkewExpect
import all PowerGap.PaceRapidStableSum
import all PowerGap.PaceRapidSymmetricDegree
import all PowerGap.PaceRapidTierFit
import all PowerGap.PaceRapidTierSchedule
import all PowerGap.PaceRapidTraceCost
import all PowerGap.PaceRapidTransposeBlocks
import all PowerGap.PaceRapidTripleTerms
import all PowerGap.PaceRapidTurnTolerance
import all PowerGap.PaceRapidTwoAscents
import all PowerGap.PaceRapidWeakObstruction
import all PowerGap.PaceRapidWeightedDerivative
import all PowerGap.PaceRawFit
import all PowerGap.PaceRayScore
import all PowerGap.PaceRemovalBudget
import all PowerGap.PaceRootBand
import all PowerGap.PaceSampleCost
import all PowerGap.PaceScoreCost
import all PowerGap.PaceScoreOdds
import all PowerGap.PaceScoreRows
import all PowerGap.PaceScreenRow
import all PowerGap.PaceShieldedRule
import all PowerGap.PaceSignedNoise
import all PowerGap.PaceSliceConflict
import all PowerGap.PaceSliceOrbit
import all PowerGap.PaceSliceProjection
import all PowerGap.PaceSlotPairs
import all PowerGap.PaceSlotQuadruples
import all PowerGap.PaceSlotTest
import all PowerGap.PaceSmallInitial
import all PowerGap.PaceSparseProduct
import all PowerGap.PaceSparseProjection
import all PowerGap.PaceSpectralMinor
import all PowerGap.PaceSphericalCode
import all PowerGap.PaceSpreadRise
import all PowerGap.PaceSquareCount
import all PowerGap.PaceSteadyLedger
import all PowerGap.PaceSummandActions
import all PowerGap.PaceSummandEstimates
import all PowerGap.PaceSymLaw
import all PowerGap.PaceSymmetricDegree
import all PowerGap.PaceTermFinish
import all PowerGap.PaceTermLabels
import all PowerGap.PaceTermPrice
import all PowerGap.PaceTermPriceAll
import all PowerGap.PaceTierRemoval
import all PowerGap.PaceTwiceInserts
import all PowerGap.PaceTwoAscents
import all PowerGap.PaceWalshFreeze
import all PowerGap.PaceWalshTags
import all PowerGap.PaceWeakScale
import all PowerGap.PaceWordTest
import all PowerGap.RangeThreeScale
import all PowerGap.RangeTwoScale
import Lean

#check BGT.Gap.Power.criterion_squared
#print axioms BGT.Gap.Power.criterion_squared
#check BGT.Gap.Power.growth_squared
#print axioms BGT.Gap.Power.growth_squared
#check BGT.Gap.Power.growth_squared_log_ratio
#print axioms BGT.Gap.Power.growth_squared_log_ratio
#check BGT.Gap.Power.growth_squared_relative
#print axioms BGT.Gap.Power.growth_squared_relative
#check BGT.Gap.Power.image_reserve
#print axioms BGT.Gap.Power.image_reserve
#check BGT.Gap.Power.ascent
#print axioms BGT.Gap.Power.ascent
#check BGT.Gap.Power.ascent_binary
#print axioms BGT.Gap.Power.ascent_binary
#check BGT.Gap.Power.ascent_generated
#print axioms BGT.Gap.Power.ascent_generated
#check BGT.Gap.Power.SeriesCriterion.transfer
#print axioms BGT.Gap.Power.SeriesCriterion.transfer
#check BGT.Gap.Power.growth_from_series
#print axioms BGT.Gap.Power.growth_from_series
#check BGT.Gap.Power.grid_growth
#print axioms BGT.Gap.Power.grid_growth
#check BGT.Gap.Power.growth_short_series
#print axioms BGT.Gap.Power.growth_short_series
#check BGT.Gap.Power.splice
#print axioms BGT.Gap.Power.splice
#check BGT.Gap.Power.rebase
#print axioms BGT.Gap.Power.rebase
#check BGT.Gap.Power.escape_power
#print axioms BGT.Gap.Power.escape_power
#check BGT.Gap.Power.section_powers
#print axioms BGT.Gap.Power.section_powers
#check BGT.Gap.Power.restart_section
#print axioms BGT.Gap.Power.restart_section
#check BGT.Gap.Power.growth_subquotient
#print axioms BGT.Gap.Power.growth_subquotient
#check BGT.Gap.Power.normal_generators
#print axioms BGT.Gap.Power.normal_generators
#check BGT.Gap.Power.commutator_generators
#print axioms BGT.Gap.Power.commutator_generators
#check BGT.Gap.Power.derived_generators
#print axioms BGT.Gap.Power.derived_generators
#check BGT.Gap.Power.finite_down_test
#print axioms BGT.Gap.Power.finite_down_test
#check BGT.Gap.Power.growth_derived
#print axioms BGT.Gap.Power.growth_derived
#check BGT.Gap.Power.soluble_growth
#print axioms BGT.Gap.Power.soluble_growth
#check BGT.Gap.Power.Length.pair_not_prime
#print axioms BGT.Gap.Power.Length.pair_not_prime
#check BGT.Gap.Power.Length.weight_lower
#print axioms BGT.Gap.Power.Length.weight_lower
#check BGT.Gap.Power.Length.image_weight
#print axioms BGT.Gap.Power.Length.image_weight
#check BGT.Gap.Power.Length.auto_dvd
#print axioms BGT.Gap.Power.Length.auto_dvd
#check BGT.Gap.Power.Length.projective_degree
#print axioms BGT.Gap.Power.Length.projective_degree
#check BGT.Gap.Power.Length.Earlier.stabilizer
#print axioms BGT.Gap.Power.Length.Earlier.stabilizer
#check BGT.Gap.Power.Length.action_fee
#print axioms BGT.Gap.Power.Length.action_fee
#check BGT.Gap.Power.Length.reduce_prime
#print axioms BGT.Gap.Power.Length.reduce_prime
#check BGT.Gap.Power.two_layers_at
#print axioms BGT.Gap.Power.two_layers_at
#check BGT.Gap.Power.commute_step
#print axioms BGT.Gap.Power.commute_step
#check BGT.Gap.Power.uniform_separation
#print axioms BGT.Gap.Power.uniform_separation
#check BGT.Gap.Power.stationary_layer
#print axioms BGT.Gap.Power.stationary_layer
#check BGT.Gap.Power.Path.double
#print axioms BGT.Gap.Power.Path.double
#check BGT.Gap.Power.Path.count
#print axioms BGT.Gap.Power.Path.count
#check BGT.Gap.Power.Thin.stabilize
#print axioms BGT.Gap.Power.Thin.stabilize
#check BGT.Gap.Power.action_budget
#print axioms BGT.Gap.Power.action_budget
#check BGT.Gap.Power.perfect_reduction
#print axioms BGT.Gap.Power.perfect_reduction
#check BGT.Gap.Power.reach_bracket
#print axioms BGT.Gap.Power.reach_bracket
#check BGT.Gap.Power.Thin.finite_end
#print axioms BGT.Gap.Power.Thin.finite_end
#check BGT.Gap.Power.Thin.image_vn
#print axioms BGT.Gap.Power.Thin.image_vn
#check BGT.Gap.Power.perfect_quotient
#print axioms BGT.Gap.Power.perfect_quotient
#check BGT.Gap.Power.ball_linear
#print axioms BGT.Gap.Power.ball_linear
#check BGT.Gap.Power.log_budget
#print axioms BGT.Gap.Power.log_budget
#check BGT.Gap.Power.growth_or_perfect
#print axioms BGT.Gap.Power.growth_or_perfect
#check BGT.Gap.Power.growth_outside
#print axioms BGT.Gap.Power.growth_outside
#check BGT.Gap.Power.growth_residually_soluble
#print axioms BGT.Gap.Power.growth_residually_soluble
#check BGT.Gap.Power.SeriesAt.simple
#print axioms BGT.Gap.Power.SeriesAt.simple
#check BGT.Gap.Power.Common.series
#print axioms BGT.Gap.Power.Common.series
#check BGT.Gap.Power.Common.virtual
#print axioms BGT.Gap.Power.Common.virtual
#check BGT.Gap.Power.Common.through_diameter
#print axioms BGT.Gap.Power.Common.through_diameter
#check BGT.Gap.Power.common_square
#print axioms BGT.Gap.Power.common_square
#check BGT.Gap.Power.short_series_squared
#print axioms BGT.Gap.Power.short_series_squared
#check BGT.Gap.Power.group_square
#print axioms BGT.Gap.Power.group_square
#check BGT.Gap.Power.simple_square
#print axioms BGT.Gap.Power.simple_square
#check BGT.Gap.Power.Certificate.lower
#print axioms BGT.Gap.Power.Certificate.lower
#check BGT.Gap.Power.Certificate.diameter
#print axioms BGT.Gap.Power.Certificate.diameter
#check BGT.Gap.Power.Test.test_point
#print axioms BGT.Gap.Power.Test.test_point
#check BGT.Gap.Power.Test.select
#print axioms BGT.Gap.Power.Test.select
#check BGT.Gap.Power.Test.clipped_residual
#print axioms BGT.Gap.Power.Test.clipped_residual
#check BGT.Gap.Power.Test.letter_tail
#print axioms BGT.Gap.Power.Test.letter_tail
#check BGT.Gap.Power.Test.scale_cut
#print axioms BGT.Gap.Power.Test.scale_cut
#check BGT.Gap.Power.Wave.smooth
#print axioms BGT.Gap.Power.Wave.smooth
#check BGT.Gap.Power.Wave.smoothing
#print axioms BGT.Gap.Power.Wave.smoothing
#check BGT.Gap.Power.Wave.reach
#print axioms BGT.Gap.Power.Wave.reach
#check BGT.Gap.Power.Test.score_bound
#print axioms BGT.Gap.Power.Test.score_bound
#check BGT.Gap.Power.Test.trace_test
#print axioms BGT.Gap.Power.Test.trace_test
#check BGT.Gap.Power.Test.trace_rank
#print axioms BGT.Gap.Power.Test.trace_rank
#check BGT.Gap.Power.Test.letter_window
#print axioms BGT.Gap.Power.Test.letter_window
#check BGT.Gap.Power.compression
#print axioms BGT.Gap.Power.compression
#check BGT.Gap.Power.Compression.leak_word
#print axioms BGT.Gap.Power.Compression.leak_word
#check BGT.Gap.Power.Displacement.loss_word
#print axioms BGT.Gap.Power.Displacement.loss_word
#check BGT.Gap.Power.Displacement.bracket_small
#print axioms BGT.Gap.Power.Displacement.bracket_small
#check BGT.Gap.Power.Compression.restart
#print axioms BGT.Gap.Power.Compression.restart
#check BGT.Gap.Power.TowerRoom.reentry
#print axioms BGT.Gap.Power.TowerRoom.reentry
#check BGT.Gap.Power.Least.detects
#print axioms BGT.Gap.Power.Least.detects
#check BGT.Gap.Power.Scale.witness
#print axioms BGT.Gap.Power.Scale.witness
#check BGT.Gap.Power.Separated.family
#print axioms BGT.Gap.Power.Separated.family
#check BGT.Gap.Power.ProductCover.quadratic
#print axioms BGT.Gap.Power.ProductCover.quadratic
#check BGT.Gap.Power.quadratic_packing
#print axioms BGT.Gap.Power.quadratic_packing
#check BGT.Gap.Power.Scale.operator_step
#print axioms BGT.Gap.Power.Scale.operator_step
#check BGT.Gap.Power.MatrixBound.iterate
#print axioms BGT.Gap.Power.MatrixBound.iterate
#check BGT.Gap.Power.quadratic_matrix_bound
#print axioms BGT.Gap.Power.quadratic_matrix_bound
#check BGT.Gap.Power.MatrixBound.certificate
#print axioms BGT.Gap.Power.MatrixBound.certificate
#check BGT.Gap.Power.certified_two
#print axioms BGT.Gap.Power.certified_two
#check BGT.Gap.Power.certified_range
#print axioms BGT.Gap.Power.certified_range
#check BGT.Gap.Power.simple_diameter
#print axioms BGT.Gap.Power.simple_diameter
#check BGT.Gap.Power.cubic_of_packing
#print axioms BGT.Gap.Power.cubic_of_packing
#check BGT.Gap.Power.quartic_of_packing
#print axioms BGT.Gap.Power.quartic_of_packing
#check BGT.Gap.Power.Rotations.polar
#print axioms BGT.Gap.Power.Rotations.polar
#check BGT.Gap.Power.Rotations.trace_word
#print axioms BGT.Gap.Power.Rotations.trace_word
#check BGT.Gap.Power.ProductCover.from_rotations
#print axioms BGT.Gap.Power.ProductCover.from_rotations
#check BGT.Gap.Power.Compression.reciprocal
#print axioms BGT.Gap.Power.Compression.reciprocal
#check BGT.Gap.Power.Scale.from_rotations
#print axioms BGT.Gap.Power.Scale.from_rotations
#check BGT.Gap.Power.Sequence.certificate
#print axioms BGT.Gap.Power.Sequence.certificate
#check BGT.Gap.Power.RotationSaving.levels
#print axioms BGT.Gap.Power.RotationSaving.levels
#check BGT.Gap.Power.gain_gt
#print axioms BGT.Gap.Power.gain_gt
#check BGT.Gap.Power.gain_of_rotations
#print axioms BGT.Gap.Power.gain_of_rotations
#check BGT.Gap.Power.Rotations.joint_cost
#print axioms BGT.Gap.Power.Rotations.joint_cost
#check BGT.Gap.Power.Rotations.volume_cost
#print axioms BGT.Gap.Power.Rotations.volume_cost
#check BGT.Gap.Power.Rotations.Dense.descend
#print axioms BGT.Gap.Power.Rotations.Dense.descend
#check BGT.Gap.Power.Rotations.Preserves.letters
#print axioms BGT.Gap.Power.Rotations.Preserves.letters
#check BGT.Gap.Power.Rotations.selection
#print axioms BGT.Gap.Power.Rotations.selection
#check BGT.Gap.Power.Rotations.packing_lift
#print axioms BGT.Gap.Power.Rotations.packing_lift
#check BGT.Gap.Power.Rotations.packing_of_expansion
#print axioms BGT.Gap.Power.Rotations.packing_of_expansion
#check BGT.Gap.Power.Rotations.OneParameter.saving
#print axioms BGT.Gap.Power.Rotations.OneParameter.saving
#check BGT.Gap.Power.Rotations.select_data
#print axioms BGT.Gap.Power.Rotations.select_data
#check BGT.Gap.Power.Rotations.Weak.fix
#print axioms BGT.Gap.Power.Rotations.Weak.fix
#check BGT.Gap.Power.Rotations.Diagonal.functional
#print axioms BGT.Gap.Power.Rotations.Diagonal.functional
#check BGT.Gap.Power.Rotations.Rigid.cut
#print axioms BGT.Gap.Power.Rotations.Rigid.cut
#check BGT.Gap.Power.Rotations.window
#print axioms BGT.Gap.Power.Rotations.window
#check BGT.Gap.Power.Rotations.Rigid.median
#print axioms BGT.Gap.Power.Rotations.Rigid.median
#check BGT.Gap.Power.Rotations.Rigid.transfer
#print axioms BGT.Gap.Power.Rotations.Rigid.transfer
#check BGT.Gap.Power.Rotations.NoSplitAfter.median
#print axioms BGT.Gap.Power.Rotations.NoSplitAfter.median
#check BGT.Gap.Power.Rotations.weighted_layers
#print axioms BGT.Gap.Power.Rotations.weighted_layers
#check BGT.Gap.Power.Rotations.Optimal.test
#print axioms BGT.Gap.Power.Rotations.Optimal.test
#check BGT.Gap.Power.Rotations.weighted_comparison
#print axioms BGT.Gap.Power.Rotations.weighted_comparison
#check BGT.Gap.Power.Rotations.short_law
#print axioms BGT.Gap.Power.Rotations.short_law
#check BGT.Gap.Power.Rotations.Law.Compares.fixed
#print axioms BGT.Gap.Power.Rotations.Law.Compares.fixed
#check BGT.Gap.Power.Rotations.TiltBound.mean_shift
#print axioms BGT.Gap.Power.Rotations.TiltBound.mean_shift
#check BGT.Gap.Power.Rotations.TiltBound.tilt_shift
#print axioms BGT.Gap.Power.Rotations.TiltBound.tilt_shift
#check BGT.Gap.Power.Rotations.gram_cut
#print axioms BGT.Gap.Power.Rotations.gram_cut
#check BGT.Gap.Power.Rotations.Rigid.skew
#print axioms BGT.Gap.Power.Rotations.Rigid.skew
#check BGT.Gap.Power.Rotations.ScalarTest.real_case
#print axioms BGT.Gap.Power.Rotations.ScalarTest.real_case
#check BGT.Gap.Power.Rotations.ScalarTest.complex_case
#print axioms BGT.Gap.Power.Rotations.ScalarTest.complex_case
#check BGT.Gap.Power.Rotations.ScalarTest.quaternionic_case
#print axioms BGT.Gap.Power.Rotations.ScalarTest.quaternionic_case
#check BGT.Gap.Power.Rotations.central_polar
#print axioms BGT.Gap.Power.Rotations.central_polar
#check BGT.Gap.Power.Rotations.correct_unit
#print axioms BGT.Gap.Power.Rotations.correct_unit
#check BGT.Gap.Power.Rotations.Extension.adjust
#print axioms BGT.Gap.Power.Rotations.Extension.adjust
#check BGT.Gap.Power.Rotations.Retained.test
#print axioms BGT.Gap.Power.Rotations.Retained.test
#check BGT.Gap.Power.Rotations.Retained.extend
#print axioms BGT.Gap.Power.Rotations.Retained.extend
#check BGT.Gap.Power.Rotations.scalar_block
#print axioms BGT.Gap.Power.Rotations.scalar_block
#check BGT.Gap.Power.Rotations.scaleStages
#print axioms BGT.Gap.Power.Rotations.scaleStages
#check BGT.Gap.Power.Rotations.Tracks.price_bound
#print axioms BGT.Gap.Power.Rotations.Tracks.price_bound
#check BGT.Gap.Power.Rotations.Cap.pullback
#print axioms BGT.Gap.Power.Rotations.Cap.pullback
#check BGT.Gap.Power.Rotations.ready_obstruction
#print axioms BGT.Gap.Power.Rotations.ready_obstruction
#check BGT.Gap.Power.Rotations.Ready.matrix_space
#print axioms BGT.Gap.Power.Rotations.Ready.matrix_space
#check BGT.Gap.Power.Rotations.mat_act
#print axioms BGT.Gap.Power.Rotations.mat_act
#check BGT.Gap.Power.Rotations.Ready.pair_space
#print axioms BGT.Gap.Power.Rotations.Ready.pair_space
#check BGT.Gap.Power.Rotations.Fits.pair
#print axioms BGT.Gap.Power.Rotations.Fits.pair
#check BGT.Gap.Power.Rotations.Covariance.peak
#print axioms BGT.Gap.Power.Rotations.Covariance.peak
#check BGT.Gap.Power.Rotations.marginal_cov
#print axioms BGT.Gap.Power.Rotations.marginal_cov
#check BGT.Gap.Power.Rotations.Sketch.fourth
#print axioms BGT.Gap.Power.Rotations.Sketch.fourth
#check BGT.Gap.Power.Rotations.Sketch.cov_row
#print axioms BGT.Gap.Power.Rotations.Sketch.cov_row
#check BGT.Gap.Power.Rotations.Sketch.mix_variance
#print axioms BGT.Gap.Power.Rotations.Sketch.mix_variance
#check BGT.Gap.Power.Rotations.Sketch.contract_quad
#print axioms BGT.Gap.Power.Rotations.Sketch.contract_quad
#check BGT.Gap.Power.Rotations.Sketch.weight_cov
#print axioms BGT.Gap.Power.Rotations.Sketch.weight_cov
#check BGT.Gap.Power.Rotations.Sketch.piece_bound
#print axioms BGT.Gap.Power.Rotations.Sketch.piece_bound
#check BGT.Gap.Power.Rotations.Sketch.sampled_mean
#print axioms BGT.Gap.Power.Rotations.Sketch.sampled_mean
#check BGT.Gap.Power.Rotations.Sketch.pack_cov
#print axioms BGT.Gap.Power.Rotations.Sketch.pack_cov
#check BGT.Gap.Power.Rotations.Sketch.purity_eq
#print axioms BGT.Gap.Power.Rotations.Sketch.purity_eq
#check BGT.Gap.Power.Rotations.Sketch.column_change
#print axioms BGT.Gap.Power.Rotations.Sketch.column_change
#check BGT.Gap.Power.Rotations.Sketch.product_change
#print axioms BGT.Gap.Power.Rotations.Sketch.product_change
#check BGT.Gap.Power.Rotations.Sketch.sample_move
#print axioms BGT.Gap.Power.Rotations.Sketch.sample_move
#check BGT.Gap.Power.Rotations.Sketch.test_small
#print axioms BGT.Gap.Power.Rotations.Sketch.test_small
#check BGT.Gap.Power.Rotations.Sketch.probe_cell
#print axioms BGT.Gap.Power.Rotations.Sketch.probe_cell
#check BGT.Gap.Power.Rotations.Sketch.trace_min
#print axioms BGT.Gap.Power.Rotations.Sketch.trace_min
#check BGT.Gap.Power.Rotations.Sketch.scalar_cut
#print axioms BGT.Gap.Power.Rotations.Sketch.scalar_cut
#check BGT.Gap.Power.Rotations.Sketch.sampled_fit
#print axioms BGT.Gap.Power.Rotations.Sketch.sampled_fit
#check BGT.Gap.Power.Rotations.Sketch.discarded
#print axioms BGT.Gap.Power.Rotations.Sketch.discarded
#check BGT.Gap.Power.Rotations.Sketch.recovered
#print axioms BGT.Gap.Power.Rotations.Sketch.recovered
#check BGT.Gap.Power.Rotations.Sketch.no_sample
#print axioms BGT.Gap.Power.Rotations.Sketch.no_sample
#check BGT.Gap.Power.Rotations.Sketch.mono_inner
#print axioms BGT.Gap.Power.Rotations.Sketch.mono_inner
#check BGT.Gap.Power.Rotations.Sketch.lift_pure
#print axioms BGT.Gap.Power.Rotations.Sketch.lift_pure
#check BGT.Gap.Power.Rotations.Sketch.displacement
#print axioms BGT.Gap.Power.Rotations.Sketch.displacement
#check BGT.Gap.Power.Rotations.Sketch.slice_displacement
#print axioms BGT.Gap.Power.Rotations.Sketch.slice_displacement
#check BGT.Gap.Power.Rotations.Sketch.no_flat
#print axioms BGT.Gap.Power.Rotations.Sketch.no_flat
#check BGT.Gap.Power.Rotations.Sketch.energy_gain
#print axioms BGT.Gap.Power.Rotations.Sketch.energy_gain
#check BGT.Gap.Power.Rotations.Sketch.Below.compress
#print axioms BGT.Gap.Power.Rotations.Sketch.Below.compress
#check BGT.Gap.Power.Rotations.Sketch.Charge.increase
#print axioms BGT.Gap.Power.Rotations.Sketch.Charge.increase
#check BGT.Gap.Power.Rotations.Sketch.CaptureBudget.common
#print axioms BGT.Gap.Power.Rotations.Sketch.CaptureBudget.common
#check BGT.Gap.Power.Rotations.Sketch.capture_cost
#print axioms BGT.Gap.Power.Rotations.Sketch.capture_cost
#check BGT.Gap.Power.Rotations.Sketch.capture_small
#print axioms BGT.Gap.Power.Rotations.Sketch.capture_small
#check BGT.Gap.Power.Rotations.Sketch.capture_large
#print axioms BGT.Gap.Power.Rotations.Sketch.capture_large
#check BGT.Gap.Power.Rotations.Sketch.Captures.dual
#print axioms BGT.Gap.Power.Rotations.Sketch.Captures.dual
#check BGT.Gap.Power.Rotations.Sketch.rigid_rel
#print axioms BGT.Gap.Power.Rotations.Sketch.rigid_rel
#check BGT.Gap.Power.Rotations.Sketch.common
#print axioms BGT.Gap.Power.Rotations.Sketch.common
#check BGT.Gap.Power.Rotations.Sketch.first_flat
#print axioms BGT.Gap.Power.Rotations.Sketch.first_flat
#check BGT.Gap.Power.Rotations.Sketch.first_capture
#print axioms BGT.Gap.Power.Rotations.Sketch.first_capture
#check BGT.Gap.Power.Rotations.Sketch.small_output
#print axioms BGT.Gap.Power.Rotations.Sketch.small_output
#check BGT.Gap.Power.Rotations.Sketch.peel_move
#print axioms BGT.Gap.Power.Rotations.Sketch.peel_move
#check BGT.Gap.Power.Rotations.Sketch.Spread.return_flat
#print axioms BGT.Gap.Power.Rotations.Sketch.Spread.return_flat
#check BGT.Gap.Power.Rotations.Sketch.return_small
#print axioms BGT.Gap.Power.Rotations.Sketch.return_small
#check BGT.Gap.Power.Rotations.Sketch.one_removal
#print axioms BGT.Gap.Power.Rotations.Sketch.one_removal
#check BGT.Gap.Power.Rotations.Sketch.repeat_removal
#print axioms BGT.Gap.Power.Rotations.Sketch.repeat_removal
#check BGT.Gap.Power.Rotations.Sketch.approximation
#print axioms BGT.Gap.Power.Rotations.Sketch.approximation
#check BGT.Gap.Power.Rotations.Sketch.unit_flat
#print axioms BGT.Gap.Power.Rotations.Sketch.unit_flat
#check BGT.Gap.Power.Rotations.Sketch.unit_fixed
#print axioms BGT.Gap.Power.Rotations.Sketch.unit_fixed
#check BGT.Gap.Power.Rotations.Sketch.insert_inner
#print axioms BGT.Gap.Power.Rotations.Sketch.insert_inner
#check BGT.Gap.Power.Rotations.Sketch.insert_rotate
#print axioms BGT.Gap.Power.Rotations.Sketch.insert_rotate
#check BGT.Gap.Power.Rotations.Sketch.unit_cross
#print axioms BGT.Gap.Power.Rotations.Sketch.unit_cross
#check BGT.Gap.Power.Rotations.Sketch.part_norm
#print axioms BGT.Gap.Power.Rotations.Sketch.part_norm
#check BGT.Gap.Power.Rotations.Sketch.assembly_spread
#print axioms BGT.Gap.Power.Rotations.Sketch.assembly_spread
#check BGT.Gap.Power.Rotations.Sketch.inserts_orth
#print axioms BGT.Gap.Power.Rotations.Sketch.inserts_orth
#check BGT.Gap.Power.Rotations.Sketch.inserts_project
#print axioms BGT.Gap.Power.Rotations.Sketch.inserts_project
#check BGT.Gap.Power.Rotations.Sketch.pair_resolution
#print axioms BGT.Gap.Power.Rotations.Sketch.pair_resolution
#check BGT.Gap.Power.Rotations.Sketch.focus_rotate
#print axioms BGT.Gap.Power.Rotations.Sketch.focus_rotate
#check BGT.Gap.Power.Rotations.Sketch.telescope_slots
#print axioms BGT.Gap.Power.Rotations.Sketch.telescope_slots
#check BGT.Gap.Power.Rotations.Sketch.assembly_motion
#print axioms BGT.Gap.Power.Rotations.Sketch.assembly_motion
#check BGT.Gap.Power.Rotations.Sketch.part_motion
#print axioms BGT.Gap.Power.Rotations.Sketch.part_motion
#check BGT.Gap.Power.Rotations.Sketch.productAt_fixed
#print axioms BGT.Gap.Power.Rotations.Sketch.productAt_fixed
#check BGT.Gap.Power.Rotations.Sketch.design_length
#print axioms BGT.Gap.Power.Rotations.Sketch.design_length
#check BGT.Gap.Power.Rotations.Sketch.design_from_comparison
#print axioms BGT.Gap.Power.Rotations.Sketch.design_from_comparison
#check BGT.Gap.Power.Rotations.Sketch.short_design
#print axioms BGT.Gap.Power.Rotations.Sketch.short_design
#check BGT.Gap.Power.Rotations.Sketch.reversible_sym
#print axioms BGT.Gap.Power.Rotations.Sketch.reversible_sym
#check BGT.Gap.Power.Rotations.Sketch.MomentLaw.sym
#print axioms BGT.Gap.Power.Rotations.Sketch.MomentLaw.sym
#check BGT.Gap.Power.Rotations.Sketch.design
#print axioms BGT.Gap.Power.Rotations.Sketch.design
#check BGT.Gap.Power.Rotations.Sketch.Design.right
#print axioms BGT.Gap.Power.Rotations.Sketch.Design.right
#check BGT.Gap.Power.Rotations.Sketch.atom_word
#print axioms BGT.Gap.Power.Rotations.Sketch.atom_word
#check BGT.Gap.Power.Rotations.Sketch.atom_central
#print axioms BGT.Gap.Power.Rotations.Sketch.atom_central
#check BGT.Gap.Power.Rotations.Sketch.from_design
#print axioms BGT.Gap.Power.Rotations.Sketch.from_design
#check BGT.Gap.Power.Rotations.Sketch.design_obstruction
#print axioms BGT.Gap.Power.Rotations.Sketch.design_obstruction
#check BGT.Gap.Power.Rotations.Sketch.Tangent.admissible
#print axioms BGT.Gap.Power.Rotations.Sketch.Tangent.admissible
#check BGT.Gap.Power.Rotations.Sketch.Tangent.remainder
#print axioms BGT.Gap.Power.Rotations.Sketch.Tangent.remainder
#check BGT.Gap.Power.Rotations.Sketch.PolyTest.mul
#print axioms BGT.Gap.Power.Rotations.Sketch.PolyTest.mul
#check BGT.Gap.Power.Rotations.Sketch.Jet.mul
#print axioms BGT.Gap.Power.Rotations.Sketch.Jet.mul
#check BGT.Gap.Power.Rotations.Sketch.MomentLaw.poly
#print axioms BGT.Gap.Power.Rotations.Sketch.MomentLaw.poly
#check BGT.Gap.Power.Rotations.Sketch.integral_derivative
#print axioms BGT.Gap.Power.Rotations.Sketch.integral_derivative
#check BGT.Gap.Power.Rotations.Sketch.realTr_bound
#print axioms BGT.Gap.Power.Rotations.Sketch.realTr_bound
#check BGT.Gap.Power.Rotations.Sketch.realTr_rank
#print axioms BGT.Gap.Power.Rotations.Sketch.realTr_rank
#check BGT.Gap.Power.Rotations.Sketch.tau_bound
#print axioms BGT.Gap.Power.Rotations.Sketch.tau_bound
#check BGT.Gap.Power.Rotations.Sketch.MatrixTest.mul
#print axioms BGT.Gap.Power.Rotations.Sketch.MatrixTest.mul
#check BGT.Gap.Power.Rotations.Sketch.RealWord.mean
#print axioms BGT.Gap.Power.Rotations.Sketch.RealWord.mean
#check BGT.Gap.Power.Rotations.Sketch.Tangent.spun
#print axioms BGT.Gap.Power.Rotations.Sketch.Tangent.spun
#check BGT.Gap.Power.Rotations.Sketch.insert_succ
#print axioms BGT.Gap.Power.Rotations.Sketch.insert_succ
#check BGT.Gap.Power.Rotations.Sketch.Thin.insert
#print axioms BGT.Gap.Power.Rotations.Sketch.Thin.insert
#check BGT.Gap.Power.Rotations.Sketch.Tangent.alt
#print axioms BGT.Gap.Power.Rotations.Sketch.Tangent.alt
#check BGT.Gap.Power.Rotations.Sketch.Tangent.weighted
#print axioms BGT.Gap.Power.Rotations.Sketch.Tangent.weighted
#check BGT.Gap.Power.Rotations.Sketch.Tangent.power_right
#print axioms BGT.Gap.Power.Rotations.Sketch.Tangent.power_right
#check BGT.Gap.Power.Rotations.Sketch.loopSum_bound
#print axioms BGT.Gap.Power.Rotations.Sketch.loopSum_bound
#check BGT.Gap.Power.Rotations.Sketch.Tangent.loop_weight
#print axioms BGT.Gap.Power.Rotations.Sketch.Tangent.loop_weight
#check BGT.Gap.Power.Rotations.Sketch.Tangent.loop_average
#print axioms BGT.Gap.Power.Rotations.Sketch.Tangent.loop_average
#check BGT.Gap.Power.Rotations.Sketch.cross_thin
#print axioms BGT.Gap.Power.Rotations.Sketch.cross_thin
#check BGT.Gap.Power.Rotations.Sketch.cross_product_sum
#print axioms BGT.Gap.Power.Rotations.Sketch.cross_product_sum
#check BGT.Gap.Power.Rotations.Sketch.hull_rank
#print axioms BGT.Gap.Power.Rotations.Sketch.hull_rank
#check BGT.Gap.Power.Rotations.Sketch.shield
#print axioms BGT.Gap.Power.Rotations.Sketch.shield
#check BGT.Gap.Power.Rotations.Sketch.units4_comm
#print axioms BGT.Gap.Power.Rotations.Sketch.units4_comm
#check BGT.Gap.Power.Rotations.Sketch.Shield.tangent
#print axioms BGT.Gap.Power.Rotations.Sketch.Shield.tangent
#check BGT.Gap.Power.Rotations.Sketch.adjustedPair_change
#print axioms BGT.Gap.Power.Rotations.Sketch.adjustedPair_change
#check BGT.Gap.Power.Rotations.Sketch.skewSumTest_exact
#print axioms BGT.Gap.Power.Rotations.Sketch.skewSumTest_exact
#check BGT.Gap.Power.Rotations.Sketch.skewSumTest_bound
#print axioms BGT.Gap.Power.Rotations.Sketch.skewSumTest_bound
#check BGT.Gap.Power.Rotations.Sketch.fullDiff_bound
#print axioms BGT.Gap.Power.Rotations.Sketch.fullDiff_bound
#check BGT.Gap.Power.Rotations.Sketch.loop_weak
#print axioms BGT.Gap.Power.Rotations.Sketch.loop_weak
#check BGT.Gap.Power.Rotations.Sketch.trace_residual_square
#print axioms BGT.Gap.Power.Rotations.Sketch.trace_residual_square
#check BGT.Gap.Power.Rotations.Sketch.trace_residual_mean
#print axioms BGT.Gap.Power.Rotations.Sketch.trace_residual_mean
#check BGT.Gap.Power.Rotations.Sketch.symmetric_average
#print axioms BGT.Gap.Power.Rotations.Sketch.symmetric_average
#check BGT.Gap.Power.Rotations.Sketch.sample_errors
#print axioms BGT.Gap.Power.Rotations.Sketch.sample_errors
#check BGT.Gap.Power.Rotations.Sketch.moment_sample_cost
#print axioms BGT.Gap.Power.Rotations.Sketch.moment_sample_cost
#check BGT.Gap.Power.Rotations.Sketch.Design.linear
#print axioms BGT.Gap.Power.Rotations.Sketch.Design.linear
#check BGT.Gap.Power.Rotations.Sketch.ctau_adj
#print axioms BGT.Gap.Power.Rotations.Sketch.ctau_adj
#check BGT.Gap.Power.Rotations.Sketch.ctau_bound
#print axioms BGT.Gap.Power.Rotations.Sketch.ctau_bound
#check BGT.Gap.Power.Rotations.Sketch.missing_terms
#print axioms BGT.Gap.Power.Rotations.Sketch.missing_terms
#check BGT.Gap.Power.Rotations.Sketch.pair_expand
#print axioms BGT.Gap.Power.Rotations.Sketch.pair_expand
#check BGT.Gap.Power.Rotations.Sketch.loop_equation
#print axioms BGT.Gap.Power.Rotations.Sketch.loop_equation
#check BGT.Gap.Power.Rotations.Sketch.GoodTrace.meets
#print axioms BGT.Gap.Power.Rotations.Sketch.GoodTrace.meets
#check BGT.Gap.Power.Rotations.Sketch.reversed_equations
#print axioms BGT.Gap.Power.Rotations.Sketch.reversed_equations
#check BGT.Gap.Power.Rotations.Sketch.Meets.triangular
#print axioms BGT.Gap.Power.Rotations.Sketch.Meets.triangular
#check BGT.Gap.Power.Rotations.Sketch.simultaneous_recursion
#print axioms BGT.Gap.Power.Rotations.Sketch.simultaneous_recursion
#check BGT.Gap.Power.Rotations.Sketch.moments_summable
#print axioms BGT.Gap.Power.Rotations.Sketch.moments_summable
#check BGT.Gap.Power.Rotations.Sketch.Meets.first
#print axioms BGT.Gap.Power.Rotations.Sketch.Meets.first
#check BGT.Gap.Power.Rotations.Sketch.Meets.second
#print axioms BGT.Gap.Power.Rotations.Sketch.Meets.second
#check BGT.Gap.Power.Rotations.Sketch.start_row
#print axioms BGT.Gap.Power.Rotations.Sketch.start_row
#check BGT.Gap.Power.Rotations.Sketch.end_col
#print axioms BGT.Gap.Power.Rotations.Sketch.end_col
#check BGT.Gap.Power.Rotations.Sketch.commutator_step
#print axioms BGT.Gap.Power.Rotations.Sketch.commutator_step
#check BGT.Gap.Power.Rotations.Sketch.Design.commutator
#print axioms BGT.Gap.Power.Rotations.Sketch.Design.commutator
#check BGT.Gap.Power.Rotations.Sketch.Design.can_square
#print axioms BGT.Gap.Power.Rotations.Sketch.Design.can_square
#check BGT.Gap.Power.Rotations.Sketch.unit_cap
#print axioms BGT.Gap.Power.Rotations.Sketch.unit_cap
#check BGT.Gap.Power.Rotations.Sketch.cap_lower
#print axioms BGT.Gap.Power.Rotations.Sketch.cap_lower
#check BGT.Gap.Power.Rotations.Sketch.SmallAngles.overlap
#print axioms BGT.Gap.Power.Rotations.Sketch.SmallAngles.overlap
#check BGT.Gap.Power.Rotations.Sketch.SmallAngles.card
#print axioms BGT.Gap.Power.Rotations.Sketch.SmallAngles.card
#check BGT.Gap.Power.Rotations.Sketch.SmallAngles.price
#print axioms BGT.Gap.Power.Rotations.Sketch.SmallAngles.price
#check BGT.Gap.Power.Rotations.Sketch.angle_cluster
#print axioms BGT.Gap.Power.Rotations.Sketch.angle_cluster
#check BGT.Gap.Power.Rotations.Sketch.frame_inner
#print axioms BGT.Gap.Power.Rotations.Sketch.frame_inner
#check BGT.Gap.Power.Rotations.Sketch.singular_cut
#print axioms BGT.Gap.Power.Rotations.Sketch.singular_cut
#check BGT.Gap.Power.Rotations.Sketch.singular_factors
#print axioms BGT.Gap.Power.Rotations.Sketch.singular_factors
#check BGT.Gap.Power.Rotations.Sketch.factor_cost
#print axioms BGT.Gap.Power.Rotations.Sketch.factor_cost
#check BGT.Gap.Power.Rotations.Sketch.deviation_square
#print axioms BGT.Gap.Power.Rotations.Sketch.deviation_square
#check BGT.Gap.Power.Rotations.Sketch.near_scalar_price
#print axioms BGT.Gap.Power.Rotations.Sketch.near_scalar_price
#check BGT.Gap.Power.Rotations.Sketch.ad_trace
#print axioms BGT.Gap.Power.Rotations.Sketch.ad_trace
#check BGT.Gap.Power.Rotations.Sketch.adAverage_bound
#print axioms BGT.Gap.Power.Rotations.Sketch.adAverage_bound
#check BGT.Gap.Power.Rotations.Sketch.BiasedWord.cut
#print axioms BGT.Gap.Power.Rotations.Sketch.BiasedWord.cut
#check BGT.Gap.Power.Rotations.Sketch.ad_motion
#print axioms BGT.Gap.Power.Rotations.Sketch.ad_motion
#check BGT.Gap.Power.Rotations.Sketch.project_separate
#print axioms BGT.Gap.Power.Rotations.Sketch.project_separate
#check BGT.Gap.Power.Rotations.Sketch.almost_fixed_count
#print axioms BGT.Gap.Power.Rotations.Sketch.almost_fixed_count
#check BGT.Gap.Power.Rotations.Sketch.turn_relative
#print axioms BGT.Gap.Power.Rotations.Sketch.turn_relative
#check BGT.Gap.Power.Rotations.Sketch.orbit_limit
#print axioms BGT.Gap.Power.Rotations.Sketch.orbit_limit
#check BGT.Gap.Power.Rotations.Sketch.resolution_floor
#print axioms BGT.Gap.Power.Rotations.Sketch.resolution_floor
#check BGT.Gap.Power.Rotations.Sketch.orbit_fit
#print axioms BGT.Gap.Power.Rotations.Sketch.orbit_fit
#check BGT.Gap.Power.Rotations.Sketch.width_margin
#print axioms BGT.Gap.Power.Rotations.Sketch.width_margin
#check BGT.Gap.Power.Rotations.Sketch.telescope_card
#print axioms BGT.Gap.Power.Rotations.Sketch.telescope_card
#check BGT.Gap.Power.Rotations.Sketch.scaled_part
#print axioms BGT.Gap.Power.Rotations.Sketch.scaled_part
#check BGT.Gap.Power.Rotations.Sketch.many_means
#print axioms BGT.Gap.Power.Rotations.Sketch.many_means
#check BGT.Gap.Power.Rotations.Sketch.counting_block
#print axioms BGT.Gap.Power.Rotations.Sketch.counting_block
#check BGT.Gap.Power.Rotations.Sketch.from_counting
#print axioms BGT.Gap.Power.Rotations.Sketch.from_counting
#check BGT.Gap.Power.Rotations.Sketch.counting_obstruction
#print axioms BGT.Gap.Power.Rotations.Sketch.counting_obstruction
#check BGT.Gap.Power.Rotations.Sketch.tests_gain
#print axioms BGT.Gap.Power.Rotations.Sketch.tests_gain
#check BGT.Gap.Power.Rotations.Sketch.tests_length
#print axioms BGT.Gap.Power.Rotations.Sketch.tests_length
#check BGT.Gap.Power.Rotations.Sketch.survives
#print axioms BGT.Gap.Power.Rotations.Sketch.survives
#check BGT.Gap.Power.Rotations.Sketch.Surviving.advance
#print axioms BGT.Gap.Power.Rotations.Sketch.Surviving.advance
#check BGT.Gap.Power.Rotations.Sketch.PartOrbit.run
#print axioms BGT.Gap.Power.Rotations.Sketch.PartOrbit.run
#check BGT.Gap.Power.Rotations.Sketch.PartOrbit.no_tests
#print axioms BGT.Gap.Power.Rotations.Sketch.PartOrbit.no_tests
#check BGT.Gap.Power.Rotations.Sketch.basis_success
#print axioms BGT.Gap.Power.Rotations.Sketch.basis_success
#check BGT.Gap.Power.Rotations.Sketch.pass_axis
#print axioms BGT.Gap.Power.Rotations.Sketch.pass_axis
#check BGT.Gap.Power.Rotations.Sketch.Counting.one_test
#print axioms BGT.Gap.Power.Rotations.Sketch.Counting.one_test
#check BGT.Gap.Power.Rotations.Sketch.Counting.tests
#print axioms BGT.Gap.Power.Rotations.Sketch.Counting.tests
#check BGT.Gap.Power.Rotations.Sketch.weak_obstruction
#print axioms BGT.Gap.Power.Rotations.Sketch.weak_obstruction
#check BGT.Gap.Power.Rotations.Sketch.from_weak
#print axioms BGT.Gap.Power.Rotations.Sketch.from_weak
#check BGT.Gap.Power.Rotations.Sketch.weak_necessary
#print axioms BGT.Gap.Power.Rotations.Sketch.weak_necessary
#check BGT.Gap.Power.Rotations.Sketch.slack_bound
#print axioms BGT.Gap.Power.Rotations.Sketch.slack_bound
#check BGT.Gap.Power.Rotations.Sketch.weak_box
#print axioms BGT.Gap.Power.Rotations.Sketch.weak_box
#check BGT.Gap.Power.Rotations.Sketch.weak_fee
#print axioms BGT.Gap.Power.Rotations.Sketch.weak_fee
#check BGT.Gap.Power.Rotations.Sketch.weak_allowed
#print axioms BGT.Gap.Power.Rotations.Sketch.weak_allowed
#check BGT.Gap.Power.Rotations.Sketch.WeakFamily.make_law
#print axioms BGT.Gap.Power.Rotations.Sketch.WeakFamily.make_law
#check BGT.Gap.Power.Rotations.Sketch.WeakLaw.words
#print axioms BGT.Gap.Power.Rotations.Sketch.WeakLaw.words
#check BGT.Gap.Power.Rotations.Sketch.gauss_exp
#print axioms BGT.Gap.Power.Rotations.Sketch.gauss_exp
#check BGT.Gap.Power.Rotations.Sketch.height_grows
#print axioms BGT.Gap.Power.Rotations.Sketch.height_grows
#check BGT.Gap.Power.Rotations.Sketch.peakList_mean
#print axioms BGT.Gap.Power.Rotations.Sketch.peakList_mean
#check BGT.Gap.Power.Rotations.Sketch.peakList_count
#print axioms BGT.Gap.Power.Rotations.Sketch.peakList_count
#check BGT.Gap.Power.Rotations.Sketch.choose_cheap
#print axioms BGT.Gap.Power.Rotations.Sketch.choose_cheap
#check BGT.Gap.Power.Rotations.Sketch.GaussianReach.disperses
#print axioms BGT.Gap.Power.Rotations.Sketch.GaussianReach.disperses
#check BGT.Gap.Power.Rotations.Sketch.radial_move
#print axioms BGT.Gap.Power.Rotations.Sketch.radial_move
#check BGT.Gap.Power.Rotations.Sketch.away_inner
#print axioms BGT.Gap.Power.Rotations.Sketch.away_inner
#check BGT.Gap.Power.Rotations.Sketch.height_margin
#print axioms BGT.Gap.Power.Rotations.Sketch.height_margin
#check BGT.Gap.Power.Rotations.Sketch.bary_hit
#print axioms BGT.Gap.Power.Rotations.Sketch.bary_hit
#check BGT.Gap.Power.Rotations.Sketch.loss_reach
#print axioms BGT.Gap.Power.Rotations.Sketch.loss_reach
#check BGT.Gap.Power.Rotations.Sketch.FitsBasis.disperses
#print axioms BGT.Gap.Power.Rotations.Sketch.FitsBasis.disperses
#check BGT.Gap.Power.Rotations.Sketch.mean_obstruction
#print axioms BGT.Gap.Power.Rotations.Sketch.mean_obstruction
#check BGT.Gap.Power.Rotations.Sketch.from_means
#print axioms BGT.Gap.Power.Rotations.Sketch.from_means
#check BGT.Gap.Power.Rotations.Sketch.mean_necessary
#print axioms BGT.Gap.Power.Rotations.Sketch.mean_necessary
#check BGT.Gap.Power.Rotations.Sketch.gibbs_mean
#print axioms BGT.Gap.Power.Rotations.Sketch.gibbs_mean
#check BGT.Gap.Power.Rotations.Sketch.logSum_tangent
#print axioms BGT.Gap.Power.Rotations.Sketch.logSum_tangent
#check BGT.Gap.Power.Rotations.Sketch.tilt_mono
#print axioms BGT.Gap.Power.Rotations.Sketch.tilt_mono
#check BGT.Gap.Power.Rotations.Sketch.gibbs_lipschitz
#print axioms BGT.Gap.Power.Rotations.Sketch.gibbs_lipschitz
#check BGT.Gap.Power.Rotations.Sketch.dyad_rot
#print axioms BGT.Gap.Power.Rotations.Sketch.dyad_rot
#check BGT.Gap.Power.Rotations.Sketch.output_mono
#print axioms BGT.Gap.Power.Rotations.Sketch.output_mono
#check BGT.Gap.Power.Rotations.Sketch.utility_advantage
#print axioms BGT.Gap.Power.Rotations.Sketch.utility_advantage
#check BGT.Gap.Power.Rotations.Sketch.response_change_penalty
#print axioms BGT.Gap.Power.Rotations.Sketch.response_change_penalty
#check BGT.Gap.Power.Rotations.Sketch.field_fit
#print axioms BGT.Gap.Power.Rotations.Sketch.field_fit
#check BGT.Gap.Power.Rotations.Sketch.field_move
#print axioms BGT.Gap.Power.Rotations.Sketch.field_move
#check BGT.Gap.Power.Rotations.Sketch.damped
#print axioms BGT.Gap.Power.Rotations.Sketch.damped
#check BGT.Gap.Power.Rotations.Sketch.damped_residual
#print axioms BGT.Gap.Power.Rotations.Sketch.damped_residual
#check BGT.Gap.Power.Rotations.Sketch.potential_plane
#print axioms BGT.Gap.Power.Rotations.Sketch.potential_plane
#check BGT.Gap.Power.Rotations.Sketch.potential_integrable
#print axioms BGT.Gap.Power.Rotations.Sketch.potential_integrable
#check BGT.Gap.Power.Rotations.Sketch.interim_mono
#print axioms BGT.Gap.Power.Rotations.Sketch.interim_mono
#check BGT.Gap.Power.Rotations.Sketch.mixture_mono
#print axioms BGT.Gap.Power.Rotations.Sketch.mixture_mono
#check BGT.Gap.Power.Rotations.Sketch.penalty_exists
#print axioms BGT.Gap.Power.Rotations.Sketch.penalty_exists
#check BGT.Gap.Power.Rotations.Sketch.penalty_move
#print axioms BGT.Gap.Power.Rotations.Sketch.penalty_move
#check BGT.Gap.Power.Rotations.Sketch.gauss_pair
#print axioms BGT.Gap.Power.Rotations.Sketch.gauss_pair
#check BGT.Gap.Power.Rotations.Sketch.gaussNormSq
#print axioms BGT.Gap.Power.Rotations.Sketch.gaussNormSq
#check BGT.Gap.Power.Rotations.Sketch.basis_prior
#print axioms BGT.Gap.Power.Rotations.Sketch.basis_prior
#check BGT.Gap.Power.Rotations.Sketch.mixture_upper
#print axioms BGT.Gap.Power.Rotations.Sketch.mixture_upper
#check BGT.Gap.Power.Rotations.Sketch.mixture_shape
#print axioms BGT.Gap.Power.Rotations.Sketch.mixture_shape
#check BGT.Gap.Power.Rotations.Sketch.mixture_axis
#print axioms BGT.Gap.Power.Rotations.Sketch.mixture_axis
#check BGT.Gap.Power.Rotations.Sketch.moment_symmetric
#print axioms BGT.Gap.Power.Rotations.Sketch.moment_symmetric
#check BGT.Gap.Power.Rotations.Sketch.residual_global
#print axioms BGT.Gap.Power.Rotations.Sketch.residual_global
#check BGT.Gap.Power.Rotations.Sketch.residual_subspace
#print axioms BGT.Gap.Power.Rotations.Sketch.residual_subspace
#check BGT.Gap.Power.Rotations.Sketch.temp_dust
#print axioms BGT.Gap.Power.Rotations.Sketch.temp_dust
#check BGT.Gap.Power.Rotations.Sketch.WeakLaw.weight
#print axioms BGT.Gap.Power.Rotations.Sketch.WeakLaw.weight
#check BGT.Gap.Power.Rotations.Sketch.WeakLaw.transfer
#print axioms BGT.Gap.Power.Rotations.Sketch.WeakLaw.transfer
#check BGT.Gap.Power.Rotations.Sketch.WeakLaw.matrix_shift
#print axioms BGT.Gap.Power.Rotations.Sketch.WeakLaw.matrix_shift
#check BGT.Gap.Power.Rotations.Sketch.WeakLaw.penalty_shift
#print axioms BGT.Gap.Power.Rotations.Sketch.WeakLaw.penalty_shift
#check BGT.Gap.Power.Rotations.Sketch.WeakLaw.field_rot
#print axioms BGT.Gap.Power.Rotations.Sketch.WeakLaw.field_rot
#check BGT.Gap.Power.Rotations.Sketch.WeakLaw.transverse_rot
#print axioms BGT.Gap.Power.Rotations.Sketch.WeakLaw.transverse_rot
#check BGT.Gap.Power.Rotations.Sketch.WeakLaw.fixed_residual
#print axioms BGT.Gap.Power.Rotations.Sketch.WeakLaw.fixed_residual
#check BGT.Gap.Power.Rotations.Sketch.WeakFamily.rotation_rigid
#print axioms BGT.Gap.Power.Rotations.Sketch.WeakFamily.rotation_rigid
#check BGT.Gap.Power.Rotations.Sketch.WeakFamily.common
#print axioms BGT.Gap.Power.Rotations.Sketch.WeakFamily.common
#check BGT.Gap.Power.Rotations.Sketch.WeakFamily.cut
#print axioms BGT.Gap.Power.Rotations.Sketch.WeakFamily.cut
#check BGT.Gap.Power.Rotations.Sketch.capture_sq
#print axioms BGT.Gap.Power.Rotations.Sketch.capture_sq
#check BGT.Gap.Power.Rotations.Sketch.few_budget
#print axioms BGT.Gap.Power.Rotations.Sketch.few_budget
#check BGT.Gap.Power.Rotations.Sketch.few_removed
#print axioms BGT.Gap.Power.Rotations.Sketch.few_removed
#check BGT.Gap.Power.Rotations.Sketch.MedianCut.removed
#print axioms BGT.Gap.Power.Rotations.Sketch.MedianCut.removed
#check BGT.Gap.Power.Rotations.Sketch.WeakFamily.good_inputs
#print axioms BGT.Gap.Power.Rotations.Sketch.WeakFamily.good_inputs
#check BGT.Gap.Power.Rotations.Sketch.transverse_move
#print axioms BGT.Gap.Power.Rotations.Sketch.transverse_move
#check BGT.Gap.Power.Rotations.Sketch.MedianCut.smooth
#print axioms BGT.Gap.Power.Rotations.Sketch.MedianCut.smooth
#check BGT.Gap.Power.Rotations.Sketch.WeakFamily.select
#print axioms BGT.Gap.Power.Rotations.Sketch.WeakFamily.select
#check BGT.Gap.Power.Rotations.Sketch.from_single
#print axioms BGT.Gap.Power.Rotations.Sketch.from_single
#check BGT.Gap.Power.Rotations.Sketch.single_necessary
#print axioms BGT.Gap.Power.Rotations.Sketch.single_necessary
#check BGT.Gap.Power.Rotations.Sketch.MedianCut.is_scalar
#print axioms BGT.Gap.Power.Rotations.Sketch.MedianCut.is_scalar
#check BGT.Gap.Power.Rotations.Sketch.ScalarOn.trace
#print axioms BGT.Gap.Power.Rotations.Sketch.ScalarOn.trace
#check BGT.Gap.Power.Rotations.Sketch.ScalarOn.bounds
#print axioms BGT.Gap.Power.Rotations.Sketch.ScalarOn.bounds
#check BGT.Gap.Power.Rotations.Sketch.moment_hs
#print axioms BGT.Gap.Power.Rotations.Sketch.moment_hs
#check BGT.Gap.Power.Rotations.Sketch.Selected.axis
#print axioms BGT.Gap.Power.Rotations.Sketch.Selected.axis
#check BGT.Gap.Power.Rotations.Sketch.Selected.hs
#print axioms BGT.Gap.Power.Rotations.Sketch.Selected.hs
#check BGT.Gap.Power.Rotations.Sketch.meanSq_split
#print axioms BGT.Gap.Power.Rotations.Sketch.meanSq_split
#check BGT.Gap.Power.Rotations.Sketch.loss_total
#print axioms BGT.Gap.Power.Rotations.Sketch.loss_total
#check BGT.Gap.Power.Rotations.Sketch.Selected.large
#print axioms BGT.Gap.Power.Rotations.Sketch.Selected.large
#check BGT.Gap.Power.Rotations.Sketch.charPair_ext
#print axioms BGT.Gap.Power.Rotations.Sketch.charPair_ext
#check BGT.Gap.Power.Rotations.Sketch.gaussian_rot
#print axioms BGT.Gap.Power.Rotations.Sketch.gaussian_rot
#check BGT.Gap.Power.Rotations.Sketch.mix_law
#print axioms BGT.Gap.Power.Rotations.Sketch.mix_law
#check BGT.Gap.Power.Rotations.Sketch.add_law
#print axioms BGT.Gap.Power.Rotations.Sketch.add_law
#check BGT.Gap.Power.Rotations.Sketch.wick4
#print axioms BGT.Gap.Power.Rotations.Sketch.wick4
#check BGT.Gap.Power.Rotations.Sketch.gauss_four_eq
#print axioms BGT.Gap.Power.Rotations.Sketch.gauss_four_eq
#check BGT.Gap.Power.Rotations.Sketch.gauss_abs
#print axioms BGT.Gap.Power.Rotations.Sketch.gauss_abs
#check BGT.Gap.Power.Rotations.Sketch.gibbs_deviation
#print axioms BGT.Gap.Power.Rotations.Sketch.gibbs_deviation
#check BGT.Gap.Power.Rotations.Sketch.response_deviation
#print axioms BGT.Gap.Power.Rotations.Sketch.response_deviation
#check BGT.Gap.Power.Rotations.Sketch.spreadAt_avg
#print axioms BGT.Gap.Power.Rotations.Sketch.spreadAt_avg
#check BGT.Gap.Power.Rotations.Sketch.first_deficit
#print axioms BGT.Gap.Power.Rotations.Sketch.first_deficit
#check BGT.Gap.Power.Rotations.Sketch.noise_increase
#print axioms BGT.Gap.Power.Rotations.Sketch.noise_increase
#check BGT.Gap.Power.Rotations.Sketch.raw_deficit
#print axioms BGT.Gap.Power.Rotations.Sketch.raw_deficit
#check BGT.Gap.Power.Rotations.Sketch.clip_mean
#print axioms BGT.Gap.Power.Rotations.Sketch.clip_mean
#check BGT.Gap.Power.Rotations.Sketch.field_deficit
#print axioms BGT.Gap.Power.Rotations.Sketch.field_deficit
#check BGT.Gap.Power.Rotations.Sketch.Selected.energy
#print axioms BGT.Gap.Power.Rotations.Sketch.Selected.energy
#check BGT.Gap.Power.Rotations.Sketch.Selected.lower
#print axioms BGT.Gap.Power.Rotations.Sketch.Selected.lower
#check BGT.Gap.Power.Rotations.Sketch.spin_law
#print axioms BGT.Gap.Power.Rotations.Sketch.spin_law
#check BGT.Gap.Power.Rotations.Sketch.spinScore_both
#print axioms BGT.Gap.Power.Rotations.Sketch.spinScore_both
#check BGT.Gap.Power.Rotations.Sketch.speed_avg
#print axioms BGT.Gap.Power.Rotations.Sketch.speed_avg
#check BGT.Gap.Power.Rotations.Sketch.path_finish
#print axioms BGT.Gap.Power.Rotations.Sketch.path_finish
#check BGT.Gap.Power.Rotations.Sketch.rotation_variance
#print axioms BGT.Gap.Power.Rotations.Sketch.rotation_variance
#check BGT.Gap.Power.Rotations.Sketch.skew_motion
#print axioms BGT.Gap.Power.Rotations.Sketch.skew_motion
#check BGT.Gap.Power.Rotations.Sketch.skew_estimate
#print axioms BGT.Gap.Power.Rotations.Sketch.skew_estimate
#check BGT.Gap.Power.Rotations.Sketch.gauss_radius_four
#print axioms BGT.Gap.Power.Rotations.Sketch.gauss_radius_four
#check BGT.Gap.Power.Rotations.Sketch.gauss_radius_var
#print axioms BGT.Gap.Power.Rotations.Sketch.gauss_radius_var
#check BGT.Gap.Power.Rotations.Sketch.transverse_probe_id
#print axioms BGT.Gap.Power.Rotations.Sketch.transverse_probe_id
#check BGT.Gap.Power.Rotations.Sketch.transverse_probe_skew
#print axioms BGT.Gap.Power.Rotations.Sketch.transverse_probe_skew
#check BGT.Gap.Power.Rotations.Sketch.probe_clip
#print axioms BGT.Gap.Power.Rotations.Sketch.probe_clip
#check BGT.Gap.Power.Rotations.Sketch.response_skew
#print axioms BGT.Gap.Power.Rotations.Sketch.response_skew
#check BGT.Gap.Power.Rotations.Sketch.skew_room
#print axioms BGT.Gap.Power.Rotations.Sketch.skew_room
#check BGT.Gap.Power.Rotations.Sketch.transverse_sum_small
#print axioms BGT.Gap.Power.Rotations.Sketch.transverse_sum_small
#check BGT.Gap.Power.Rotations.Sketch.map_four
#print axioms BGT.Gap.Power.Rotations.Sketch.map_four
#check BGT.Gap.Power.Rotations.Sketch.product_switch
#print axioms BGT.Gap.Power.Rotations.Sketch.product_switch
#check BGT.Gap.Power.Rotations.Sketch.probe_error
#print axioms BGT.Gap.Power.Rotations.Sketch.probe_error
#check BGT.Gap.Power.Rotations.Sketch.Selected.small_subspace
#print axioms BGT.Gap.Power.Rotations.Sketch.Selected.small_subspace
#check BGT.Gap.Power.Rotations.Sketch.Selected.probe_low
#print axioms BGT.Gap.Power.Rotations.Sketch.Selected.probe_low
#check BGT.Gap.Power.Rotations.Sketch.Selected.probe_fitted
#print axioms BGT.Gap.Power.Rotations.Sketch.Selected.probe_fitted
#check BGT.Gap.Power.Rotations.Sketch.probe_parts
#print axioms BGT.Gap.Power.Rotations.Sketch.probe_parts
#check BGT.Gap.Power.Rotations.Sketch.compress_skew
#print axioms BGT.Gap.Power.Rotations.Sketch.compress_skew
#check BGT.Gap.Power.Rotations.Sketch.scalar_small_hs
#print axioms BGT.Gap.Power.Rotations.Sketch.scalar_small_hs
#check BGT.Gap.Power.Rotations.Sketch.probe_scalar_hs
#print axioms BGT.Gap.Power.Rotations.Sketch.probe_scalar_hs
#check BGT.Gap.Power.Rotations.Sketch.Selected.approx
#print axioms BGT.Gap.Power.Rotations.Sketch.Selected.approx
#check BGT.Gap.Power.Rotations.Sketch.Selected.symm
#print axioms BGT.Gap.Power.Rotations.Sketch.Selected.symm
#check BGT.Gap.Power.Rotations.Sketch.Selected.skew
#print axioms BGT.Gap.Power.Rotations.Sketch.Selected.skew
#check BGT.Gap.Power.Rotations.Sketch.WeakFamily.probe_cut
#print axioms BGT.Gap.Power.Rotations.Sketch.WeakFamily.probe_cut
#check BGT.Gap.Power.Rotations.Sketch.Selected.probe_fixed
#print axioms BGT.Gap.Power.Rotations.Sketch.Selected.probe_fixed
#check BGT.Gap.Power.Rotations.Sketch.Selected.probe_cell
#print axioms BGT.Gap.Power.Rotations.Sketch.Selected.probe_cell
#check BGT.Gap.Power.Rotations.Sketch.mixed_symmetric
#print axioms BGT.Gap.Power.Rotations.Sketch.mixed_symmetric
#check BGT.Gap.Power.Rotations.Sketch.mixed_test
#print axioms BGT.Gap.Power.Rotations.Sketch.mixed_test
#check BGT.Gap.Power.Rotations.Sketch.mixed_pos
#print axioms BGT.Gap.Power.Rotations.Sketch.mixed_pos
#check BGT.Gap.Power.Rotations.Sketch.tandem_rot
#print axioms BGT.Gap.Power.Rotations.Sketch.tandem_rot
#check BGT.Gap.Power.Rotations.Sketch.mixed_fixed
#print axioms BGT.Gap.Power.Rotations.Sketch.mixed_fixed
#check BGT.Gap.Power.Rotations.Sketch.pair_truncate
#print axioms BGT.Gap.Power.Rotations.Sketch.pair_truncate
#check BGT.Gap.Power.Rotations.Sketch.mixed_hs
#print axioms BGT.Gap.Power.Rotations.Sketch.mixed_hs
#check BGT.Gap.Power.Rotations.Sketch.Selected.mixed_size
#print axioms BGT.Gap.Power.Rotations.Sketch.Selected.mixed_size
#check BGT.Gap.Power.Rotations.Sketch.upper_cost
#print axioms BGT.Gap.Power.Rotations.Sketch.upper_cost
#check BGT.Gap.Power.Rotations.Sketch.upper_witness
#print axioms BGT.Gap.Power.Rotations.Sketch.upper_witness
#check BGT.Gap.Power.Rotations.Sketch.mixed_rank
#print axioms BGT.Gap.Power.Rotations.Sketch.mixed_rank
#check BGT.Gap.Power.Rotations.Sketch.mixed_record_room
#print axioms BGT.Gap.Power.Rotations.Sketch.mixed_record_room
#check BGT.Gap.Power.Rotations.Sketch.Selected.mixed_cell
#print axioms BGT.Gap.Power.Rotations.Sketch.Selected.mixed_cell
#check BGT.Gap.Power.Rotations.Sketch.Selected.mixed_op
#print axioms BGT.Gap.Power.Rotations.Sketch.Selected.mixed_op
#check BGT.Gap.Power.Rotations.Sketch.chaos_mean
#print axioms BGT.Gap.Power.Rotations.Sketch.chaos_mean
#check BGT.Gap.Power.Rotations.Sketch.chaos_pair
#print axioms BGT.Gap.Power.Rotations.Sketch.chaos_pair
#check BGT.Gap.Power.Rotations.Sketch.quad_array
#print axioms BGT.Gap.Power.Rotations.Sketch.quad_array
#check BGT.Gap.Power.Rotations.Sketch.chaos_sq
#print axioms BGT.Gap.Power.Rotations.Sketch.chaos_sq
#check BGT.Gap.Power.Rotations.Sketch.quad_sq_le
#print axioms BGT.Gap.Power.Rotations.Sketch.quad_sq_le
#check BGT.Gap.Power.Rotations.Sketch.quad_duality
#print axioms BGT.Gap.Power.Rotations.Sketch.quad_duality
#check BGT.Gap.Power.Rotations.Sketch.quad_bessel
#print axioms BGT.Gap.Power.Rotations.Sketch.quad_bessel
#check BGT.Gap.Power.Rotations.Sketch.gram_array_sq
#print axioms BGT.Gap.Power.Rotations.Sketch.gram_array_sq
#check BGT.Gap.Power.Rotations.Sketch.series_four
#print axioms BGT.Gap.Power.Rotations.Sketch.series_four
#check BGT.Gap.Power.Rotations.Sketch.series_four_le
#print axioms BGT.Gap.Power.Rotations.Sketch.series_four_le
#check BGT.Gap.Power.Rotations.Sketch.stacked_gram
#print axioms BGT.Gap.Power.Rotations.Sketch.stacked_gram
#check BGT.Gap.Power.Rotations.Sketch.double_series
#print axioms BGT.Gap.Power.Rotations.Sketch.double_series
#check BGT.Gap.Power.Rotations.Sketch.rotate_dual
#print axioms BGT.Gap.Power.Rotations.Sketch.rotate_dual
#check BGT.Gap.Power.Rotations.Sketch.difference_quad
#print axioms BGT.Gap.Power.Rotations.Sketch.difference_quad
#check BGT.Gap.Power.Rotations.Sketch.quad_criterion
#print axioms BGT.Gap.Power.Rotations.Sketch.quad_criterion
#check BGT.Gap.Power.Rotations.Sketch.singleton_le
#print axioms BGT.Gap.Power.Rotations.Sketch.singleton_le
#check BGT.Gap.Power.Rotations.Sketch.row_identity
#print axioms BGT.Gap.Power.Rotations.Sketch.row_identity
#check BGT.Gap.Power.Rotations.Sketch.row_bound
#print axioms BGT.Gap.Power.Rotations.Sketch.row_bound
#check BGT.Gap.Power.Rotations.Sketch.absorb_second
#print axioms BGT.Gap.Power.Rotations.Sketch.absorb_second
#check BGT.Gap.Power.Rotations.Sketch.Selected.degree_two
#print axioms BGT.Gap.Power.Rotations.Sketch.Selected.degree_two
#check BGT.Gap.Power.Rotations.Sketch.translate_law
#print axioms BGT.Gap.Power.Rotations.Sketch.translate_law
#check BGT.Gap.Power.Rotations.Sketch.translate_avg
#print axioms BGT.Gap.Power.Rotations.Sketch.translate_avg
#check BGT.Gap.Power.Rotations.Sketch.twin_error_le
#print axioms BGT.Gap.Power.Rotations.Sketch.twin_error_le
#check BGT.Gap.Power.Rotations.Sketch.shift_l1
#print axioms BGT.Gap.Power.Rotations.Sketch.shift_l1
#check BGT.Gap.Power.Rotations.Sketch.even_error
#print axioms BGT.Gap.Power.Rotations.Sketch.even_error
#check BGT.Gap.Power.Rotations.Sketch.coeff_diagonal
#print axioms BGT.Gap.Power.Rotations.Sketch.coeff_diagonal
#check BGT.Gap.Power.Rotations.Sketch.conditional_approx
#print axioms BGT.Gap.Power.Rotations.Sketch.conditional_approx
#check BGT.Gap.Power.Rotations.Sketch.higher_tail
#print axioms BGT.Gap.Power.Rotations.Sketch.higher_tail
#check BGT.Gap.Power.Rotations.Sketch.tail_energy
#print axioms BGT.Gap.Power.Rotations.Sketch.tail_energy
#check BGT.Gap.Power.Rotations.Sketch.corr_symm
#print axioms BGT.Gap.Power.Rotations.Sketch.corr_symm
#check BGT.Gap.Power.Rotations.Sketch.chaos_mix_avg
#print axioms BGT.Gap.Power.Rotations.Sketch.chaos_mix_avg
#check BGT.Gap.Power.Rotations.Sketch.corr_chaos
#print axioms BGT.Gap.Power.Rotations.Sketch.corr_chaos
#check BGT.Gap.Power.Rotations.Sketch.corr_split
#print axioms BGT.Gap.Power.Rotations.Sketch.corr_split
#check BGT.Gap.Power.Rotations.Sketch.OrthogonalTail.approx
#print axioms BGT.Gap.Power.Rotations.Sketch.OrthogonalTail.approx
#check BGT.Gap.Power.Rotations.Sketch.tail_approx
#print axioms BGT.Gap.Power.Rotations.Sketch.tail_approx
#check BGT.Gap.Power.Rotations.Sketch.corr_pair_preserving
#print axioms BGT.Gap.Power.Rotations.Sketch.corr_pair_preserving
#check BGT.Gap.Power.Rotations.Sketch.common_law
#print axioms BGT.Gap.Power.Rotations.Sketch.common_law
#check BGT.Gap.Power.Rotations.Sketch.noise_square
#print axioms BGT.Gap.Power.Rotations.Sketch.noise_square
#check BGT.Gap.Power.Rotations.Sketch.fourth_bootstrap
#print axioms BGT.Gap.Power.Rotations.Sketch.fourth_bootstrap
#check BGT.Gap.Power.Rotations.Sketch.higher_fourth
#print axioms BGT.Gap.Power.Rotations.Sketch.higher_fourth
#check BGT.Gap.Power.Rotations.Sketch.evenField_corr
#print axioms BGT.Gap.Power.Rotations.Sketch.evenField_corr
#check BGT.Gap.Power.Rotations.Sketch.matrix_law
#print axioms BGT.Gap.Power.Rotations.Sketch.matrix_law
#check BGT.Gap.Power.Rotations.Sketch.matrix_bound
#print axioms BGT.Gap.Power.Rotations.Sketch.matrix_bound
#check BGT.Gap.Power.Rotations.Sketch.sign_fourth
#print axioms BGT.Gap.Power.Rotations.Sketch.sign_fourth
#check BGT.Gap.Power.Rotations.Sketch.direction_average
#print axioms BGT.Gap.Power.Rotations.Sketch.direction_average
#check BGT.Gap.Power.Rotations.Sketch.vector_variance
#print axioms BGT.Gap.Power.Rotations.Sketch.vector_variance
#check BGT.Gap.Power.Rotations.Sketch.signed_variance
#print axioms BGT.Gap.Power.Rotations.Sketch.signed_variance
#check BGT.Gap.Power.Rotations.Sketch.joint_choice
#print axioms BGT.Gap.Power.Rotations.Sketch.joint_choice
#check BGT.Gap.Power.Rotations.Sketch.variance_budget
#print axioms BGT.Gap.Power.Rotations.Sketch.variance_budget
#check BGT.Gap.Power.Rotations.Sketch.Selected.sample
#print axioms BGT.Gap.Power.Rotations.Sketch.Selected.sample
#check BGT.Gap.Power.Rotations.Sketch.sample_lower
#print axioms BGT.Gap.Power.Rotations.Sketch.sample_lower
#check BGT.Gap.Power.Rotations.Sketch.small_perturbation
#print axioms BGT.Gap.Power.Rotations.Sketch.small_perturbation
#check BGT.Gap.Power.Rotations.Sketch.fine_mesh
#print axioms BGT.Gap.Power.Rotations.Sketch.fine_mesh
#check BGT.Gap.Power.Rotations.Sketch.recorded_motion
#print axioms BGT.Gap.Power.Rotations.Sketch.recorded_motion
#check BGT.Gap.Power.Rotations.Sketch.SmoothField.on_record
#print axioms BGT.Gap.Power.Rotations.Sketch.SmoothField.on_record
#check BGT.Gap.Power.Rotations.Sketch.recorded_adjoint
#print axioms BGT.Gap.Power.Rotations.Sketch.recorded_adjoint
#check BGT.Gap.Power.Rotations.Sketch.residual_pairing
#print axioms BGT.Gap.Power.Rotations.Sketch.residual_pairing
#check BGT.Gap.Power.Rotations.Sketch.SmoothField.record_test
#print axioms BGT.Gap.Power.Rotations.Sketch.SmoothField.record_test
#check BGT.Gap.Power.Rotations.Sketch.recorded_control
#print axioms BGT.Gap.Power.Rotations.Sketch.recorded_control
#check BGT.Gap.Power.Rotations.Sketch.SmoothField.control
#print axioms BGT.Gap.Power.Rotations.Sketch.SmoothField.control
#check BGT.Gap.Power.Rotations.Sketch.controlled_price
#print axioms BGT.Gap.Power.Rotations.Sketch.controlled_price
#check BGT.Gap.Power.Rotations.Sketch.record_rank
#print axioms BGT.Gap.Power.Rotations.Sketch.record_rank
#check BGT.Gap.Power.Rotations.Sketch.SmoothField.sample_price
#print axioms BGT.Gap.Power.Rotations.Sketch.SmoothField.sample_price
#check BGT.Gap.Power.Rotations.Sketch.Selected.impossible
#print axioms BGT.Gap.Power.Rotations.Sketch.Selected.impossible
#check BGT.Gap.Power.Rotations.Sketch.no_single
#print axioms BGT.Gap.Power.Rotations.Sketch.no_single
#check BGT.Gap.Power.Rotations.Sketch.rotation_saving
#print axioms BGT.Gap.Power.Rotations.Sketch.rotation_saving
#check BGT.Gap.Power.certified_gain_range
#print axioms BGT.Gap.Power.certified_gain_range
#check BGT.Gap.Power.certified_gain
#print axioms BGT.Gap.Power.certified_gain
#check BGT.Gap.Power.gain_diameter
#print axioms BGT.Gap.Power.gain_diameter
#check BGT.Gap.Power.Fractional.step
#print axioms BGT.Gap.Power.Fractional.step
#check BGT.Gap.Power.Fractional.power
#print axioms BGT.Gap.Power.Fractional.power
#check BGT.Gap.Power.Fractional.round
#print axioms BGT.Gap.Power.Fractional.round
#check BGT.Gap.Power.Fractional.saved
#print axioms BGT.Gap.Power.Fractional.saved
#check BGT.Gap.Power.Fractional.tight
#print axioms BGT.Gap.Power.Fractional.tight
#check BGT.Gap.Power.Fractional.Levels.common
#print axioms BGT.Gap.Power.Fractional.Levels.common
#check BGT.Gap.Power.Fractional.levels
#print axioms BGT.Gap.Power.Fractional.levels
#check BGT.Gap.Power.Fractional.Levels.certificate
#print axioms BGT.Gap.Power.Fractional.Levels.certificate
#check BGT.Gap.Power.exclude_ready
#print axioms BGT.Gap.Power.exclude_ready
#check BGT.Gap.Power.packing_exact
#print axioms BGT.Gap.Power.packing_exact
#check BGT.Gap.Power.endpoint_gt
#print axioms BGT.Gap.Power.endpoint_gt
#check BGT.Gap.Power.commonCoefficient_small
#print axioms BGT.Gap.Power.commonCoefficient_small
#check BGT.Gap.Power.endpoint_certificate
#print axioms BGT.Gap.Power.endpoint_certificate
#check BGT.Gap.Power.certified_endpoint
#print axioms BGT.Gap.Power.certified_endpoint
#check BGT.Gap.Power.certified_upto
#print axioms BGT.Gap.Power.certified_upto
#check BGT.Gap.Power.endpoint_diameter
#print axioms BGT.Gap.Power.endpoint_diameter
#check BGT.Gap.Power.Rotations.Sketch.powers_dot
#print axioms BGT.Gap.Power.Rotations.Sketch.powers_dot
#check BGT.Gap.Power.Rotations.Sketch.gram_rank
#print axioms BGT.Gap.Power.Rotations.Sketch.gram_rank
#check BGT.Gap.Power.Rotations.Sketch.power_total
#print axioms BGT.Gap.Power.Rotations.Sketch.power_total
#check BGT.Gap.Power.Rotations.Sketch.power_rank
#print axioms BGT.Gap.Power.Rotations.Sketch.power_rank
#check BGT.Gap.Power.Rotations.Sketch.SmallAngles.even_sum
#print axioms BGT.Gap.Power.Rotations.Sketch.SmallAngles.even_sum
#check BGT.Gap.Power.Rotations.Sketch.SmallAngles.symmetric_bound
#print axioms BGT.Gap.Power.Rotations.Sketch.SmallAngles.symmetric_bound
#check BGT.Gap.Power.Rotations.Sketch.small_binomial
#print axioms BGT.Gap.Power.Rotations.Sketch.small_binomial
#check BGT.Gap.Power.Rotations.Sketch.SmallAngles.short_price
#print axioms BGT.Gap.Power.Rotations.Sketch.SmallAngles.short_price
#check BGT.Gap.Power.Rotations.Sketch.code_choose_cost
#print axioms BGT.Gap.Power.Rotations.Sketch.code_choose_cost
#check BGT.Gap.Power.Rotations.Sketch.SmallAngles.power_price
#print axioms BGT.Gap.Power.Rotations.Sketch.SmallAngles.power_price
#check BGT.Gap.Power.endpoint_eq
#print axioms BGT.Gap.Power.endpoint_eq
#check BGT.Gap.Power.endpoint_improves
#print axioms BGT.Gap.Power.endpoint_improves
#check BGT.Gap.Power.Rotations.Dense.per_rank
#print axioms BGT.Gap.Power.Rotations.Dense.per_rank
#check BGT.Gap.Power.Rotations.Dense.from_rank
#print axioms BGT.Gap.Power.Rotations.Dense.from_rank
#check BGT.Gap.Power.Rotations.Dense.linear_bits
#print axioms BGT.Gap.Power.Rotations.Dense.linear_bits
#check BGT.Gap.Power.Rotations.selection_from_rank
#print axioms BGT.Gap.Power.Rotations.selection_from_rank
#check BGT.Gap.Power.Rotations.Sketch.angular_rectangle_cost
#print axioms BGT.Gap.Power.Rotations.Sketch.angular_rectangle_cost
#check BGT.Gap.Power.Rotations.Sketch.SmallAngles.rectangle_price
#print axioms BGT.Gap.Power.Rotations.Sketch.SmallAngles.rectangle_price
#check BGT.Gap.Power.Rotations.Sketch.probe_tail_estimate
#print axioms BGT.Gap.Power.Rotations.Sketch.probe_tail_estimate
#check BGT.Gap.Power.Rotations.Sketch.probe_tight
#print axioms BGT.Gap.Power.Rotations.Sketch.probe_tight
#check BGT.Gap.Power.Rotations.Sketch.weighted_barrier
#print axioms BGT.Gap.Power.Rotations.Sketch.weighted_barrier
#check BGT.Gap.Power.Rotations.Sketch.weighted_test
#print axioms BGT.Gap.Power.Rotations.Sketch.weighted_test
#check BGT.Gap.Power.Rotations.Sketch.weighted_criterion
#print axioms BGT.Gap.Power.Rotations.Sketch.weighted_criterion
#check BGT.Gap.Power.Rotations.Sketch.ratio_one
#print axioms BGT.Gap.Power.Rotations.Sketch.ratio_one
#check BGT.Gap.Power.Rotations.Sketch.ratio_energy
#print axioms BGT.Gap.Power.Rotations.Sketch.ratio_energy
#check BGT.Gap.Power.Rotations.Sketch.ratio_margin
#print axioms BGT.Gap.Power.Rotations.Sketch.ratio_margin
#check BGT.Gap.Power.Rotations.Sketch.scaled_variance
#print axioms BGT.Gap.Power.Rotations.Sketch.scaled_variance
#check BGT.Gap.Power.Rotations.Sketch.ratio_rank
#print axioms BGT.Gap.Power.Rotations.Sketch.ratio_rank
#check BGT.Gap.Power.Rotations.Sketch.ratio_perturbation
#print axioms BGT.Gap.Power.Rotations.Sketch.ratio_perturbation
#check BGT.Gap.Power.Rotations.Sketch.capped_hit
#print axioms BGT.Gap.Power.Rotations.Sketch.capped_hit
#check BGT.Gap.Power.Rotations.Sketch.capped_reach
#print axioms BGT.Gap.Power.Rotations.Sketch.capped_reach
#check BGT.Gap.Power.Rotations.Sketch.boost_axis
#print axioms BGT.Gap.Power.Rotations.Sketch.boost_axis
#check BGT.Gap.Power.Rotations.Sketch.WeakLaw.fixed_boost
#print axioms BGT.Gap.Power.Rotations.Sketch.WeakLaw.fixed_boost
#check BGT.Gap.Power.Rotations.Sketch.WeakFamily.boost_inputs
#print axioms BGT.Gap.Power.Rotations.Sketch.WeakFamily.boost_inputs
#check BGT.Gap.Power.Rotations.Sketch.capped_total
#print axioms BGT.Gap.Power.Rotations.Sketch.capped_total
#check BGT.Gap.Power.Rotations.Sketch.MedianCut.smooth_boost
#print axioms BGT.Gap.Power.Rotations.Sketch.MedianCut.smooth_boost
#check BGT.Gap.Power.Rotations.Sketch.projected_scalar
#print axioms BGT.Gap.Power.Rotations.Sketch.projected_scalar
#check BGT.Gap.Power.Rotations.Sketch.projected_skew_bound
#print axioms BGT.Gap.Power.Rotations.Sketch.projected_skew_bound
#check BGT.Gap.Power.Rotations.Sketch.compress_skew_op
#print axioms BGT.Gap.Power.Rotations.Sketch.compress_skew_op
#check BGT.Gap.Power.Rotations.record_one
#print axioms BGT.Gap.Power.Rotations.record_one
#check BGT.Gap.Power.Rotations.ScalarCells.fixed_vector
#print axioms BGT.Gap.Power.Rotations.ScalarCells.fixed_vector
#check BGT.Gap.Power.Rotations.Sketch.basis_zero_step
#print axioms BGT.Gap.Power.Rotations.Sketch.basis_zero_step
#check BGT.Gap.Power.Rotations.Sketch.balanced_basis
#print axioms BGT.Gap.Power.Rotations.Sketch.balanced_basis
#check BGT.Gap.Power.Rotations.Sketch.basis_balance
#print axioms BGT.Gap.Power.Rotations.Sketch.basis_balance
#check BGT.Gap.Power.Rotations.Sketch.balanced_success
#print axioms BGT.Gap.Power.Rotations.Sketch.balanced_success
#check BGT.Gap.Power.Rotations.peak_vector
#print axioms BGT.Gap.Power.Rotations.peak_vector
#check BGT.Gap.Power.Rotations.Sketch.mixedTail_nonneg
#print axioms BGT.Gap.Power.Rotations.Sketch.mixedTail_nonneg
#check BGT.Gap.Power.Rotations.Sketch.mixed_advance
#print axioms BGT.Gap.Power.Rotations.Sketch.mixed_advance
#check BGT.Gap.Power.Rotations.Sketch.MixedWithin.step
#print axioms BGT.Gap.Power.Rotations.Sketch.MixedWithin.step
#check BGT.Gap.Power.Rotations.Sketch.mixed_zero
#print axioms BGT.Gap.Power.Rotations.Sketch.mixed_zero
#check BGT.Gap.Power.Rotations.Sketch.asymmetric_recursion
#print axioms BGT.Gap.Power.Rotations.Sketch.asymmetric_recursion
#check BGT.Gap.Power.Rotations.Sketch.asymmetric_summable
#print axioms BGT.Gap.Power.Rotations.Sketch.asymmetric_summable
#check BGT.Gap.Power.Rotations.Sketch.mix_row
#print axioms BGT.Gap.Power.Rotations.Sketch.mix_row
#check BGT.Gap.Power.Rotations.Sketch.flip_col
#print axioms BGT.Gap.Power.Rotations.Sketch.flip_col
#check BGT.Gap.Power.Rotations.Sketch.mix_start
#print axioms BGT.Gap.Power.Rotations.Sketch.mix_start
#check BGT.Gap.Power.Rotations.Sketch.flip_start
#print axioms BGT.Gap.Power.Rotations.Sketch.flip_start
#check BGT.Gap.Power.Rotations.Sketch.mixed_product
#print axioms BGT.Gap.Power.Rotations.Sketch.mixed_product
#check BGT.Gap.Power.Rotations.Sketch.word_mixed
#print axioms BGT.Gap.Power.Rotations.Sketch.word_mixed
#check BGT.Gap.Power.Rotations.Sketch.Design.can_mix
#print axioms BGT.Gap.Power.Rotations.Sketch.Design.can_mix
#check BGT.Gap.Power.Rotations.Sketch.real_product
#print axioms BGT.Gap.Power.Rotations.Sketch.real_product
#check BGT.Gap.Power.Rotations.Sketch.real_third
#print axioms BGT.Gap.Power.Rotations.Sketch.real_third
#check BGT.Gap.Power.Rotations.Sketch.rowWeight_pos
#print axioms BGT.Gap.Power.Rotations.Sketch.rowWeight_pos
#check BGT.Gap.Power.Rotations.Sketch.rowWeight_sum
#print axioms BGT.Gap.Power.Rotations.Sketch.rowWeight_sum
#check BGT.Gap.Power.Rotations.Sketch.rowWeight_bound
#print axioms BGT.Gap.Power.Rotations.Sketch.rowWeight_bound
#check BGT.Gap.Power.Rotations.Sketch.rowWeight_extract
#print axioms BGT.Gap.Power.Rotations.Sketch.rowWeight_extract
#check BGT.Gap.Power.Rotations.Sketch.weighted_mean
#print axioms BGT.Gap.Power.Rotations.Sketch.weighted_mean
#check BGT.Gap.Power.Rotations.Sketch.jet_one
#print axioms BGT.Gap.Power.Rotations.Sketch.jet_one
#check BGT.Gap.Power.Rotations.Sketch.jet_letter
#print axioms BGT.Gap.Power.Rotations.Sketch.jet_letter
#check BGT.Gap.Power.Rotations.Sketch.RotJet.mul
#print axioms BGT.Gap.Power.Rotations.Sketch.RotJet.mul
#check BGT.Gap.Power.Rotations.Sketch.RotJet.pow
#print axioms BGT.Gap.Power.Rotations.Sketch.RotJet.pow
#check BGT.Gap.Power.Rotations.Sketch.RotJet.extend
#print axioms BGT.Gap.Power.Rotations.Sketch.RotJet.extend
#check BGT.Gap.Power.Rotations.Sketch.gap_integer
#print axioms BGT.Gap.Power.Rotations.Sketch.gap_integer
#check BGT.Gap.Power.Rotations.Sketch.OutsideSpan.digit
#print axioms BGT.Gap.Power.Rotations.Sketch.OutsideSpan.digit
#check BGT.Gap.Power.Rotations.Sketch.RotJet.apart
#print axioms BGT.Gap.Power.Rotations.Sketch.RotJet.apart
#check BGT.Gap.Power.Rotations.Sketch.rot_shift_le
#print axioms BGT.Gap.Power.Rotations.Sketch.rot_shift_le
#check BGT.Gap.Power.Rotations.Sketch.OutsideSpan.extend
#print axioms BGT.Gap.Power.Rotations.Sketch.OutsideSpan.extend
#check BGT.Gap.Power.Rotations.Sketch.digit_jet
#print axioms BGT.Gap.Power.Rotations.Sketch.digit_jet
#check BGT.Gap.Power.Rotations.Sketch.JetTable.step
#print axioms BGT.Gap.Power.Rotations.Sketch.JetTable.step
#check BGT.Gap.Power.Rotations.Sketch.digits_exists
#print axioms BGT.Gap.Power.Rotations.Sketch.digits_exists
#check BGT.Gap.Power.Rotations.Sketch.tiny_span
#print axioms BGT.Gap.Power.Rotations.Sketch.tiny_span
#check BGT.Gap.Power.Rotations.Sketch.adj_coefficient
#print axioms BGT.Gap.Power.Rotations.Sketch.adj_coefficient
#check BGT.Gap.Power.Rotations.Sketch.adj_coefficient_rev
#print axioms BGT.Gap.Power.Rotations.Sketch.adj_coefficient_rev
#check BGT.Gap.Power.Rotations.Sketch.project_norm_formula
#print axioms BGT.Gap.Power.Rotations.Sketch.project_norm_formula
#check BGT.Gap.Power.Rotations.Sketch.polynomial_projection
#print axioms BGT.Gap.Power.Rotations.Sketch.polynomial_projection
#check BGT.Gap.Power.Rotations.Sketch.Admissible.product
#print axioms BGT.Gap.Power.Rotations.Sketch.Admissible.product
#check BGT.Gap.Power.Rotations.Sketch.Admissible.inverse
#print axioms BGT.Gap.Power.Rotations.Sketch.Admissible.inverse
#check BGT.Gap.Power.Rotations.Sketch.residual_rotate
#print axioms BGT.Gap.Power.Rotations.Sketch.residual_rotate
#check BGT.Gap.Power.Rotations.Sketch.residual_sub
#print axioms BGT.Gap.Power.Rotations.Sketch.residual_sub
#check BGT.Gap.Power.Rotations.Sketch.project_bessel
#print axioms BGT.Gap.Power.Rotations.Sketch.project_bessel
#check BGT.Gap.Power.Rotations.Sketch.residual_balance
#print axioms BGT.Gap.Power.Rotations.Sketch.residual_balance
#check BGT.Gap.Power.Rotations.Sketch.residual_bessel
#print axioms BGT.Gap.Power.Rotations.Sketch.residual_bessel
#check BGT.Gap.Power.Rotations.Sketch.fieldLine_le
#print axioms BGT.Gap.Power.Rotations.Sketch.fieldLine_le
#check BGT.Gap.Power.Rotations.Sketch.fieldLine_self
#print axioms BGT.Gap.Power.Rotations.Sketch.fieldLine_self
#check BGT.Gap.Power.Rotations.Sketch.fieldLine_map
#print axioms BGT.Gap.Power.Rotations.Sketch.fieldLine_map
#check BGT.Gap.Power.Rotations.Sketch.add_rank_bound
#print axioms BGT.Gap.Power.Rotations.Sketch.add_rank_bound
#check BGT.Gap.Power.Rotations.Sketch.line_rank_le
#print axioms BGT.Gap.Power.Rotations.Sketch.line_rank_le
#check BGT.Gap.Power.Rotations.Sketch.field_skew
#print axioms BGT.Gap.Power.Rotations.Sketch.field_skew
#check BGT.Gap.Power.Rotations.Sketch.field_square
#print axioms BGT.Gap.Power.Rotations.Sketch.field_square
#check BGT.Gap.Power.Rotations.Sketch.field_stable
#print axioms BGT.Gap.Power.Rotations.Sketch.field_stable
#check BGT.Gap.Power.Rotations.Sketch.perp_symmetry
#print axioms BGT.Gap.Power.Rotations.Sketch.perp_symmetry
#check BGT.Gap.Power.Rotations.Sketch.forbidden_rank
#print axioms BGT.Gap.Power.Rotations.Sketch.forbidden_rank
#check BGT.Gap.Power.Rotations.Sketch.field_free
#print axioms BGT.Gap.Power.Rotations.Sketch.field_free
#check BGT.Gap.Power.Rotations.Sketch.skew_preserves_orthogonal
#print axioms BGT.Gap.Power.Rotations.Sketch.skew_preserves_orthogonal
#check BGT.Gap.Power.Rotations.Sketch.field_orthogonal
#print axioms BGT.Gap.Power.Rotations.Sketch.field_orthogonal
#check BGT.Gap.Power.Rotations.Sketch.field_sub
#print axioms BGT.Gap.Power.Rotations.Sketch.field_sub
#check BGT.Gap.Power.Rotations.Sketch.negateOn_fix
#print axioms BGT.Gap.Power.Rotations.Sketch.negateOn_fix
#check BGT.Gap.Power.Rotations.Sketch.negateOn_flip
#print axioms BGT.Gap.Power.Rotations.Sketch.negateOn_flip
#check BGT.Gap.Power.Rotations.Sketch.negateOn_inv
#print axioms BGT.Gap.Power.Rotations.Sketch.negateOn_inv
#check BGT.Gap.Power.Rotations.Sketch.negateOn_skew
#print axioms BGT.Gap.Power.Rotations.Sketch.negateOn_skew
#check BGT.Gap.Power.Rotations.Sketch.field_sign
#print axioms BGT.Gap.Power.Rotations.Sketch.field_sign
#check BGT.Gap.Power.Rotations.Sketch.field_skew_entry_zero
#print axioms BGT.Gap.Power.Rotations.Sketch.field_skew_entry_zero
#check BGT.Gap.Power.Rotations.Sketch.field_swap_perp
#print axioms BGT.Gap.Power.Rotations.Sketch.field_swap_perp
#check BGT.Gap.Power.Rotations.Sketch.field_swap
#print axioms BGT.Gap.Power.Rotations.Sketch.field_swap
#check BGT.Gap.Power.Rotations.Sketch.perp_unit
#print axioms BGT.Gap.Power.Rotations.Sketch.perp_unit
#check BGT.Gap.Power.Rotations.Sketch.many_lines
#print axioms BGT.Gap.Power.Rotations.Sketch.many_lines
#check BGT.Gap.Power.Rotations.Sketch.LinePair.move
#print axioms BGT.Gap.Power.Rotations.Sketch.LinePair.move
#check BGT.Gap.Power.Rotations.Sketch.LinePair.grid
#print axioms BGT.Gap.Power.Rotations.Sketch.LinePair.grid
#check BGT.Gap.Power.Rotations.Sketch.ad_pure
#print axioms BGT.Gap.Power.Rotations.Sketch.ad_pure
#check BGT.Gap.Power.Rotations.Sketch.negate_difference
#print axioms BGT.Gap.Power.Rotations.Sketch.negate_difference
#check BGT.Gap.Power.Rotations.Sketch.cross_pure
#print axioms BGT.Gap.Power.Rotations.Sketch.cross_pure
#check BGT.Gap.Power.Rotations.Sketch.cross_entry
#print axioms BGT.Gap.Power.Rotations.Sketch.cross_entry
#check BGT.Gap.Power.Rotations.Sketch.cross_character
#print axioms BGT.Gap.Power.Rotations.Sketch.cross_character
#check BGT.Gap.Power.Rotations.Sketch.sign_even
#print axioms BGT.Gap.Power.Rotations.Sketch.sign_even
#check BGT.Gap.Power.Rotations.Sketch.sign_odd
#print axioms BGT.Gap.Power.Rotations.Sketch.sign_odd
#check BGT.Gap.Power.Rotations.Sketch.pair_antisymmetry
#print axioms BGT.Gap.Power.Rotations.Sketch.pair_antisymmetry
#check BGT.Gap.Power.Rotations.Sketch.GridSlots.orthogonal
#print axioms BGT.Gap.Power.Rotations.Sketch.GridSlots.orthogonal
#check BGT.Gap.Power.Rotations.Sketch.LinePair.small_cross
#print axioms BGT.Gap.Power.Rotations.Sketch.LinePair.small_cross
#check BGT.Gap.Power.Rotations.Sketch.unit_detect
#print axioms BGT.Gap.Power.Rotations.Sketch.unit_detect
#check BGT.Gap.Power.Rotations.Sketch.OnPairs.column
#print axioms BGT.Gap.Power.Rotations.Sketch.OnPairs.column
#check BGT.Gap.Power.Rotations.Sketch.OnPairs.perturb
#print axioms BGT.Gap.Power.Rotations.Sketch.OnPairs.perturb
#check BGT.Gap.Power.Rotations.Sketch.relative_norm
#print axioms BGT.Gap.Power.Rotations.Sketch.relative_norm
#check BGT.Gap.Power.Rotations.Sketch.OnPairs.unbase
#print axioms BGT.Gap.Power.Rotations.Sketch.OnPairs.unbase
#check BGT.Gap.Power.Rotations.Sketch.record_difference
#print axioms BGT.Gap.Power.Rotations.Sketch.record_difference
#check BGT.Gap.Power.Rotations.Sketch.record_small
#print axioms BGT.Gap.Power.Rotations.Sketch.record_small
#check BGT.Gap.Power.Rotations.Sketch.column_rank
#print axioms BGT.Gap.Power.Rotations.Sketch.column_rank
#check BGT.Gap.Power.Rotations.Sketch.column_image
#print axioms BGT.Gap.Power.Rotations.Sketch.column_image
#check BGT.Gap.Power.Rotations.Sketch.column_op_norm
#print axioms BGT.Gap.Power.Rotations.Sketch.column_op_norm
#check BGT.Gap.Power.Rotations.Sketch.column_separate
#print axioms BGT.Gap.Power.Rotations.Sketch.column_separate
#check BGT.Gap.Power.Rotations.Sketch.count_local
#print axioms BGT.Gap.Power.Rotations.Sketch.count_local
#check BGT.Gap.Power.Rotations.Sketch.span_residual
#print axioms BGT.Gap.Power.Rotations.Sketch.span_residual
#check BGT.Gap.Power.Rotations.Sketch.act_displacement
#print axioms BGT.Gap.Power.Rotations.Sketch.act_displacement
#check BGT.Gap.Power.Rotations.Sketch.act_invariant_norm
#print axioms BGT.Gap.Power.Rotations.Sketch.act_invariant_norm
#check BGT.Gap.Power.Rotations.Sketch.rescale_tube
#print axioms BGT.Gap.Power.Rotations.Sketch.rescale_tube
#check BGT.Gap.Power.Rotations.Sketch.entry_scale
#print axioms BGT.Gap.Power.Rotations.Sketch.entry_scale
#check BGT.Gap.Power.Rotations.Sketch.residual_uniform
#print axioms BGT.Gap.Power.Rotations.Sketch.residual_uniform
#check BGT.Gap.Power.Rotations.Sketch.small_displacement
#print axioms BGT.Gap.Power.Rotations.Sketch.small_displacement
#check BGT.Gap.Power.Rotations.Sketch.local_rigidity
#print axioms BGT.Gap.Power.Rotations.Sketch.local_rigidity
#check BGT.Gap.Power.Rotations.Sketch.cell_refine
#print axioms BGT.Gap.Power.Rotations.Sketch.cell_refine
#check BGT.Gap.Power.Rotations.Sketch.thin_net
#print axioms BGT.Gap.Power.Rotations.Sketch.thin_net
#check BGT.Gap.Power.Rotations.Sketch.digit_overflow
#print axioms BGT.Gap.Power.Rotations.Sketch.digit_overflow
#check BGT.Gap.Power.Rotations.Sketch.radix_product
#print axioms BGT.Gap.Power.Rotations.Sketch.radix_product
#check BGT.Gap.Power.Rotations.Sketch.digit_count
#print axioms BGT.Gap.Power.Rotations.Sketch.digit_count
#check BGT.Gap.Power.Rotations.Sketch.digit_dimensions
#print axioms BGT.Gap.Power.Rotations.Sketch.digit_dimensions
#check BGT.Gap.Power.Rotations.Sketch.digit_precision
#print axioms BGT.Gap.Power.Rotations.Sketch.digit_precision
#check BGT.Gap.Power.Rotations.Sketch.tower_fraction
#print axioms BGT.Gap.Power.Rotations.Sketch.tower_fraction
#check BGT.Gap.Power.Rotations.Sketch.digit_room
#print axioms BGT.Gap.Power.Rotations.Sketch.digit_room
#check BGT.Gap.Power.Rotations.Sketch.dimension_small
#print axioms BGT.Gap.Power.Rotations.Sketch.dimension_small
#check BGT.Gap.Power.Rotations.Sketch.digit_relative
#print axioms BGT.Gap.Power.Rotations.Sketch.digit_relative
#check BGT.Gap.Power.Rotations.Sketch.blade_dim
#print axioms BGT.Gap.Power.Rotations.Sketch.blade_dim
#check BGT.Gap.Power.Rotations.Sketch.graph_pair
#print axioms BGT.Gap.Power.Rotations.Sketch.graph_pair
#check BGT.Gap.Power.Rotations.Sketch.blade_inner
#print axioms BGT.Gap.Power.Rotations.Sketch.blade_inner
#check BGT.Gap.Power.Rotations.Sketch.blade_unit
#print axioms BGT.Gap.Power.Rotations.Sketch.blade_unit
#check BGT.Gap.Power.Rotations.Sketch.graph_adjoint_det
#print axioms BGT.Gap.Power.Rotations.Sketch.graph_adjoint_det
#check BGT.Gap.Power.Rotations.Sketch.graph_gram_det
#print axioms BGT.Gap.Power.Rotations.Sketch.graph_gram_det
#check BGT.Gap.Power.Rotations.Sketch.graph_diagonal_det
#print axioms BGT.Gap.Power.Rotations.Sketch.graph_diagonal_det
#check BGT.Gap.Power.Rotations.Sketch.graph_diagonal_traces
#print axioms BGT.Gap.Power.Rotations.Sketch.graph_diagonal_traces
#check BGT.Gap.Power.Rotations.Sketch.mid_left
#print axioms BGT.Gap.Power.Rotations.Sketch.mid_left
#check BGT.Gap.Power.Rotations.Sketch.mid_right
#print axioms BGT.Gap.Power.Rotations.Sketch.mid_right
#check BGT.Gap.Power.Rotations.Sketch.midpoint_eq
#print axioms BGT.Gap.Power.Rotations.Sketch.midpoint_eq
#check BGT.Gap.Power.Rotations.Sketch.midpoint_gap
#print axioms BGT.Gap.Power.Rotations.Sketch.midpoint_gap
#check BGT.Gap.Power.Rotations.Sketch.midpoint_traces
#print axioms BGT.Gap.Power.Rotations.Sketch.midpoint_traces
#check BGT.Gap.Power.Rotations.Sketch.midpoint_contract
#print axioms BGT.Gap.Power.Rotations.Sketch.midpoint_contract
#check BGT.Gap.Power.Rotations.Sketch.graph_small_slots
#print axioms BGT.Gap.Power.Rotations.Sketch.graph_small_slots
#check BGT.Gap.Power.Rotations.Sketch.graph_product
#print axioms BGT.Gap.Power.Rotations.Sketch.graph_product
#check BGT.Gap.Power.Rotations.Sketch.graph_decay
#print axioms BGT.Gap.Power.Rotations.Sketch.graph_decay
#check BGT.Gap.Power.Rotations.Sketch.wedgePowers_dot
#print axioms BGT.Gap.Power.Rotations.Sketch.wedgePowers_dot
#check BGT.Gap.Power.Rotations.Sketch.joint_gram_rank
#print axioms BGT.Gap.Power.Rotations.Sketch.joint_gram_rank
#check BGT.Gap.Power.Rotations.Sketch.gram_count
#print axioms BGT.Gap.Power.Rotations.Sketch.gram_count
#check BGT.Gap.Power.Rotations.Sketch.blade_copies
#print axioms BGT.Gap.Power.Rotations.Sketch.blade_copies
#check BGT.Gap.Power.Rotations.Sketch.blade_angle
#print axioms BGT.Gap.Power.Rotations.Sketch.blade_angle
#check BGT.Gap.Power.Rotations.Sketch.wedge_small
#print axioms BGT.Gap.Power.Rotations.Sketch.wedge_small
#check BGT.Gap.Power.Rotations.Sketch.wedge_cost
#print axioms BGT.Gap.Power.Rotations.Sketch.wedge_cost
#check BGT.Gap.Power.Rotations.Sketch.blade_gain
#print axioms BGT.Gap.Power.Rotations.Sketch.blade_gain
#check BGT.Gap.Power.Rotations.Sketch.score_net
#print axioms BGT.Gap.Power.Rotations.Sketch.score_net
#check BGT.Gap.Power.Rotations.Sketch.score_cluster
#print axioms BGT.Gap.Power.Rotations.Sketch.score_cluster
#check BGT.Gap.Power.Rotations.Sketch.joint_cluster
#print axioms BGT.Gap.Power.Rotations.Sketch.joint_cluster
#check BGT.Gap.Power.Rotations.Sketch.score_first
#print axioms BGT.Gap.Power.Rotations.Sketch.score_first
#check BGT.Gap.Power.Rotations.Sketch.score_second
#print axioms BGT.Gap.Power.Rotations.Sketch.score_second
#check BGT.Gap.Power.Rotations.Sketch.ctau_frame
#print axioms BGT.Gap.Power.Rotations.Sketch.ctau_frame
#check BGT.Gap.Power.Rotations.Sketch.ctau_sub
#print axioms BGT.Gap.Power.Rotations.Sketch.ctau_sub
#check BGT.Gap.Power.Rotations.Sketch.ctau_scale_product
#print axioms BGT.Gap.Power.Rotations.Sketch.ctau_scale_product
#check BGT.Gap.Power.Rotations.Sketch.rotTrace_error
#print axioms BGT.Gap.Power.Rotations.Sketch.rotTrace_error
#check BGT.Gap.Power.Rotations.Sketch.rotTrace_bound
#print axioms BGT.Gap.Power.Rotations.Sketch.rotTrace_bound
#check BGT.Gap.Power.Rotations.Sketch.rotTrace_inv
#print axioms BGT.Gap.Power.Rotations.Sketch.rotTrace_inv
#check BGT.Gap.Power.Rotations.Sketch.rotTrace_cycle
#print axioms BGT.Gap.Power.Rotations.Sketch.rotTrace_cycle
#check BGT.Gap.Power.Rotations.Sketch.near_multiplicative
#print axioms BGT.Gap.Power.Rotations.Sketch.near_multiplicative
#check BGT.Gap.Power.Rotations.Sketch.phase_close
#print axioms BGT.Gap.Power.Rotations.Sketch.phase_close
#check BGT.Gap.Power.Rotations.Sketch.pair_aligned
#print axioms BGT.Gap.Power.Rotations.Sketch.pair_aligned
#check BGT.Gap.Power.Rotations.Sketch.pair_real
#print axioms BGT.Gap.Power.Rotations.Sketch.pair_real
#check BGT.Gap.Power.Rotations.Sketch.phase_excluded
#print axioms BGT.Gap.Power.Rotations.Sketch.phase_excluded
#check BGT.Gap.Power.Rotations.Sketch.phase_slack
#print axioms BGT.Gap.Power.Rotations.Sketch.phase_slack
#check BGT.Gap.Power.Rotations.Sketch.near_or_low
#print axioms BGT.Gap.Power.Rotations.Sketch.near_or_low
#check BGT.Gap.Power.Rotations.Sketch.phase_bad
#print axioms BGT.Gap.Power.Rotations.Sketch.phase_bad
#check BGT.Gap.Power.Rotations.split_base
#print axioms BGT.Gap.Power.Rotations.split_base
#check BGT.Gap.Power.Rotations.split_saving
#print axioms BGT.Gap.Power.Rotations.split_saving
#check BGT.Gap.Power.Rotations.linear_cost
#print axioms BGT.Gap.Power.Rotations.linear_cost
#check BGT.Gap.Power.Rotations.linear_fit
#print axioms BGT.Gap.Power.Rotations.linear_fit
#check BGT.Gap.Power.Rotations.Sketch.locate_block
#print axioms BGT.Gap.Power.Rotations.Sketch.locate_block
#check BGT.Gap.Power.Rotations.Sketch.scale_sum
#print axioms BGT.Gap.Power.Rotations.Sketch.scale_sum
#check BGT.Gap.Power.Rotations.Sketch.scale_power
#print axioms BGT.Gap.Power.Rotations.Sketch.scale_power
#check BGT.Gap.Power.Rotations.Sketch.square_comparison
#print axioms BGT.Gap.Power.Rotations.Sketch.square_comparison
#check BGT.Gap.Power.Rotations.Sketch.squareRank_nonneg
#print axioms BGT.Gap.Power.Rotations.Sketch.squareRank_nonneg
#check BGT.Gap.Power.Rotations.Sketch.square_budget
#print axioms BGT.Gap.Power.Rotations.Sketch.square_budget
#check BGT.Gap.Power.Rotations.Sketch.square_rank_fit
#print axioms BGT.Gap.Power.Rotations.Sketch.square_rank_fit
#check BGT.Gap.Power.Rotations.Sketch.incoherent_energy
#print axioms BGT.Gap.Power.Rotations.Sketch.incoherent_energy
#check BGT.Gap.Power.Rotations.Sketch.assembly_energy_spread
#print axioms BGT.Gap.Power.Rotations.Sketch.assembly_energy_spread
#check BGT.Gap.Power.Rotations.Sketch.rowGram_sum
#print axioms BGT.Gap.Power.Rotations.Sketch.rowGram_sum
#check BGT.Gap.Power.Rotations.Sketch.row_energy
#print axioms BGT.Gap.Power.Rotations.Sketch.row_energy
#check BGT.Gap.Power.Rotations.Sketch.row_covariance
#print axioms BGT.Gap.Power.Rotations.Sketch.row_covariance
#check BGT.Gap.Power.Rotations.Sketch.basicRow_test
#print axioms BGT.Gap.Power.Rotations.Sketch.basicRow_test
#check BGT.Gap.Power.Rotations.Sketch.basic_covariance
#print axioms BGT.Gap.Power.Rotations.Sketch.basic_covariance
#check BGT.Gap.Power.Rotations.Sketch.padEnergy_nonneg
#print axioms BGT.Gap.Power.Rotations.Sketch.padEnergy_nonneg
#check BGT.Gap.Power.Rotations.Sketch.padded_inner
#print axioms BGT.Gap.Power.Rotations.Sketch.padded_inner
#check BGT.Gap.Power.Rotations.Sketch.padded_mean
#print axioms BGT.Gap.Power.Rotations.Sketch.padded_mean
#check BGT.Gap.Power.Rotations.Sketch.padded_total
#print axioms BGT.Gap.Power.Rotations.Sketch.padded_total
#check BGT.Gap.Power.Rotations.Sketch.short_power
#print axioms BGT.Gap.Power.Rotations.Sketch.short_power
#check BGT.Gap.Power.Rotations.Sketch.pad_bound
#print axioms BGT.Gap.Power.Rotations.Sketch.pad_bound
#check BGT.Gap.Power.Rotations.Sketch.sample_variance
#print axioms BGT.Gap.Power.Rotations.Sketch.sample_variance
#check BGT.Gap.Power.Rotations.Sketch.joint_budget
#print axioms BGT.Gap.Power.Rotations.Sketch.joint_budget
#check BGT.Gap.Power.Rotations.Sketch.joint_lists
#print axioms BGT.Gap.Power.Rotations.Sketch.joint_lists
#check BGT.Gap.Power.Rotations.Sketch.rowLift_eval
#print axioms BGT.Gap.Power.Rotations.Sketch.rowLift_eval
#check BGT.Gap.Power.Rotations.Sketch.lifted_test
#print axioms BGT.Gap.Power.Rotations.Sketch.lifted_test
#check BGT.Gap.Power.Rotations.Sketch.basic_energy
#print axioms BGT.Gap.Power.Rotations.Sketch.basic_energy
#check BGT.Gap.Power.Rotations.Sketch.rowCoeff_sub
#print axioms BGT.Gap.Power.Rotations.Sketch.rowCoeff_sub
#check BGT.Gap.Power.Rotations.Sketch.kernel_product
#print axioms BGT.Gap.Power.Rotations.Sketch.kernel_product
#check BGT.Gap.Power.Rotations.Sketch.kernel_row
#print axioms BGT.Gap.Power.Rotations.Sketch.kernel_row
#check BGT.Gap.Power.Rotations.Sketch.kernel_column
#print axioms BGT.Gap.Power.Rotations.Sketch.kernel_column
#check BGT.Gap.Power.Rotations.Sketch.weighted_action
#print axioms BGT.Gap.Power.Rotations.Sketch.weighted_action
#check BGT.Gap.Power.Rotations.Sketch.padded_change
#print axioms BGT.Gap.Power.Rotations.Sketch.padded_change
#check BGT.Gap.Power.Rotations.Sketch.signed_shift
#print axioms BGT.Gap.Power.Rotations.Sketch.signed_shift
#check BGT.Gap.Power.Rotations.Sketch.signed_change
#print axioms BGT.Gap.Power.Rotations.Sketch.signed_change
#check BGT.Gap.Power.Rotations.Sketch.raw_action
#print axioms BGT.Gap.Power.Rotations.Sketch.raw_action
#check BGT.Gap.Power.Rotations.Sketch.sampled_action
#print axioms BGT.Gap.Power.Rotations.Sketch.sampled_action
#check BGT.Gap.Power.Rotations.Sketch.weighted_change
#print axioms BGT.Gap.Power.Rotations.Sketch.weighted_change
#check BGT.Gap.Power.Rotations.Sketch.padded_motion
#print axioms BGT.Gap.Power.Rotations.Sketch.padded_motion
#check BGT.Gap.Power.Rotations.Sketch.pad_cost
#print axioms BGT.Gap.Power.Rotations.Sketch.pad_cost
#check BGT.Gap.Power.Rotations.Sketch.pad_fit
#print axioms BGT.Gap.Power.Rotations.Sketch.pad_fit
#check BGT.Gap.Power.Rotations.Sketch.pad_test
#print axioms BGT.Gap.Power.Rotations.Sketch.pad_test
#check BGT.Gap.Power.Rotations.Sketch.pad_total
#print axioms BGT.Gap.Power.Rotations.Sketch.pad_total
#check BGT.Gap.Power.Rotations.Sketch.mixed_projection
#print axioms BGT.Gap.Power.Rotations.Sketch.mixed_projection
#check BGT.Gap.Power.Rotations.Sketch.Selected.projected_axis
#print axioms BGT.Gap.Power.Rotations.Sketch.Selected.projected_axis
#check BGT.Gap.Power.Rotations.Sketch.Selected.projected_energy
#print axioms BGT.Gap.Power.Rotations.Sketch.Selected.projected_energy
#check BGT.Gap.Power.Rotations.Sketch.Selected.restricted_degree
#print axioms BGT.Gap.Power.Rotations.Sketch.Selected.restricted_degree
#check BGT.Gap.Power.Rotations.Sketch.residual_variance
#print axioms BGT.Gap.Power.Rotations.Sketch.residual_variance
#check BGT.Gap.Power.Rotations.Sketch.energy_by_rank
#print axioms BGT.Gap.Power.Rotations.Sketch.energy_by_rank
#check BGT.Gap.Power.Rotations.Sketch.Selected.residual_sample
#print axioms BGT.Gap.Power.Rotations.Sketch.Selected.residual_sample
#check BGT.Gap.Power.Rotations.Sketch.subspace_margin
#print axioms BGT.Gap.Power.Rotations.Sketch.subspace_margin
#check BGT.Gap.Power.Rotations.Sketch.subspace_floor
#print axioms BGT.Gap.Power.Rotations.Sketch.subspace_floor
#check BGT.Gap.Power.Rotations.Sketch.subspace_eigen
#print axioms BGT.Gap.Power.Rotations.Sketch.subspace_eigen
#check BGT.Gap.Power.Rotations.Sketch.Selected.residual_lower
#print axioms BGT.Gap.Power.Rotations.Sketch.Selected.residual_lower
#check BGT.Gap.Power.Rotations.Sketch.captured_le
#print axioms BGT.Gap.Power.Rotations.Sketch.captured_le
#check BGT.Gap.Power.Rotations.Sketch.remaining_rank
#print axioms BGT.Gap.Power.Rotations.Sketch.remaining_rank
#check BGT.Gap.Power.Rotations.Sketch.remaining_norm
#print axioms BGT.Gap.Power.Rotations.Sketch.remaining_norm
#check BGT.Gap.Power.Rotations.Sketch.trial_eval
#print axioms BGT.Gap.Power.Rotations.Sketch.trial_eval
#check BGT.Gap.Power.Rotations.Sketch.trial_inner
#print axioms BGT.Gap.Power.Rotations.Sketch.trial_inner
#check BGT.Gap.Power.Rotations.Sketch.trial_dyad
#print axioms BGT.Gap.Power.Rotations.Sketch.trial_dyad
#check BGT.Gap.Power.Rotations.Sketch.captured_quadratic
#print axioms BGT.Gap.Power.Rotations.Sketch.captured_quadratic
#check BGT.Gap.Power.Rotations.Sketch.captured_norm
#print axioms BGT.Gap.Power.Rotations.Sketch.captured_norm
#check BGT.Gap.Power.Rotations.Sketch.projected_pairing
#print axioms BGT.Gap.Power.Rotations.Sketch.projected_pairing
#check BGT.Gap.Power.Rotations.Sketch.SmoothField.trial_test
#print axioms BGT.Gap.Power.Rotations.Sketch.SmoothField.trial_test
#check BGT.Gap.Power.Rotations.Sketch.residual_precision
#print axioms BGT.Gap.Power.Rotations.Sketch.residual_precision
#check BGT.Gap.Power.Rotations.Sketch.SmoothField.residual_motion
#print axioms BGT.Gap.Power.Rotations.Sketch.SmoothField.residual_motion
#check BGT.Gap.Power.Rotations.Sketch.recover_zero
#print axioms BGT.Gap.Power.Rotations.Sketch.recover_zero
#check BGT.Gap.Power.Rotations.Sketch.Recovers.final
#print axioms BGT.Gap.Power.Rotations.Sketch.Recovers.final
#check BGT.Gap.Power.Rotations.Sketch.Selected.recovery_step
#print axioms BGT.Gap.Power.Rotations.Sketch.Selected.recovery_step
#check BGT.Gap.Power.Rotations.Sketch.recovery_rank
#print axioms BGT.Gap.Power.Rotations.Sketch.recovery_rank
#check BGT.Gap.Power.Rotations.Sketch.Selected.adaptive_record
#print axioms BGT.Gap.Power.Rotations.Sketch.Selected.adaptive_record
#check BGT.Gap.Power.Rotations.Sketch.Selected.adaptive_price
#print axioms BGT.Gap.Power.Rotations.Sketch.Selected.adaptive_price
#check BGT.Gap.Power.Rotations.Sketch.path_min
#print axioms BGT.Gap.Power.Rotations.Sketch.path_min
#check BGT.Gap.Power.Rotations.Sketch.path_positive
#print axioms BGT.Gap.Power.Rotations.Sketch.path_positive
#check BGT.Gap.Power.Rotations.Sketch.path_recur
#print axioms BGT.Gap.Power.Rotations.Sketch.path_recur
#check BGT.Gap.Power.Rotations.Sketch.path_pay
#print axioms BGT.Gap.Power.Rotations.Sketch.path_pay
#check BGT.Gap.Power.Rotations.Sketch.path_start
#print axioms BGT.Gap.Power.Rotations.Sketch.path_start
#check BGT.Gap.Power.Rotations.Sketch.path_spend
#print axioms BGT.Gap.Power.Rotations.Sketch.path_spend
#check BGT.Gap.Power.Rotations.Sketch.PathMove.six
#print axioms BGT.Gap.Power.Rotations.Sketch.PathMove.six
#check BGT.Gap.Power.Rotations.Sketch.path_zero
#print axioms BGT.Gap.Power.Rotations.Sketch.path_zero
#check BGT.Gap.Power.Rotations.Sketch.pair_branch
#print axioms BGT.Gap.Power.Rotations.Sketch.pair_branch
#check BGT.Gap.Power.Rotations.Sketch.branch_motion
#print axioms BGT.Gap.Power.Rotations.Sketch.branch_motion
#check BGT.Gap.Power.Rotations.Sketch.branch_estimate
#print axioms BGT.Gap.Power.Rotations.Sketch.branch_estimate
#check BGT.Gap.Power.Rotations.Sketch.path_step
#print axioms BGT.Gap.Power.Rotations.Sketch.path_step
#check BGT.Gap.Power.Rotations.Sketch.path_move
#print axioms BGT.Gap.Power.Rotations.Sketch.path_move
#check BGT.Gap.Power.Rotations.Sketch.path_ready
#print axioms BGT.Gap.Power.Rotations.Sketch.path_ready
#check BGT.Gap.Power.Rotations.Sketch.path_exact
#print axioms BGT.Gap.Power.Rotations.Sketch.path_exact
#check BGT.Gap.Power.Rotations.Sketch.path_invariance
#print axioms BGT.Gap.Power.Rotations.Sketch.path_invariance
#check BGT.Gap.Power.Rotations.Sketch.small_rotMean
#print axioms BGT.Gap.Power.Rotations.Sketch.small_rotMean
#check BGT.Gap.Power.Rotations.Sketch.meanScore_nonneg
#print axioms BGT.Gap.Power.Rotations.Sketch.meanScore_nonneg
#check BGT.Gap.Power.Rotations.Sketch.meanScore_le
#print axioms BGT.Gap.Power.Rotations.Sketch.meanScore_le
#check BGT.Gap.Power.Rotations.Sketch.mean_trace
#print axioms BGT.Gap.Power.Rotations.Sketch.mean_trace
#check BGT.Gap.Power.Rotations.Sketch.mean_linear
#print axioms BGT.Gap.Power.Rotations.Sketch.mean_linear
#check BGT.Gap.Power.Rotations.Sketch.mean_adjoint
#print axioms BGT.Gap.Power.Rotations.Sketch.mean_adjoint
#check BGT.Gap.Power.Rotations.Sketch.mean_dot
#print axioms BGT.Gap.Power.Rotations.Sketch.mean_dot
#check BGT.Gap.Power.Rotations.Sketch.mean_id
#print axioms BGT.Gap.Power.Rotations.Sketch.mean_id
#check BGT.Gap.Power.Rotations.Sketch.mean_initial
#print axioms BGT.Gap.Power.Rotations.Sketch.mean_initial
#check BGT.Gap.Power.Rotations.Sketch.shifted_dot
#print axioms BGT.Gap.Power.Rotations.Sketch.shifted_dot
#check BGT.Gap.Power.Rotations.Sketch.shifted_norm
#print axioms BGT.Gap.Power.Rotations.Sketch.shifted_norm
#check BGT.Gap.Power.Rotations.Sketch.mean_cross
#print axioms BGT.Gap.Power.Rotations.Sketch.mean_cross
#check BGT.Gap.Power.Rotations.Sketch.mean_test
#print axioms BGT.Gap.Power.Rotations.Sketch.mean_test
#check BGT.Gap.Power.Rotations.Sketch.small_square
#print axioms BGT.Gap.Power.Rotations.Sketch.small_square
#check BGT.Gap.Power.Rotations.Sketch.square_adj
#print axioms BGT.Gap.Power.Rotations.Sketch.square_adj
#check BGT.Gap.Power.Rotations.Sketch.shifted_close
#print axioms BGT.Gap.Power.Rotations.Sketch.shifted_close
#check BGT.Gap.Power.Rotations.Sketch.shifted_error
#print axioms BGT.Gap.Power.Rotations.Sketch.shifted_error
#check BGT.Gap.Power.Rotations.Sketch.round_pair
#print axioms BGT.Gap.Power.Rotations.Sketch.round_pair
#check BGT.Gap.Power.Rotations.Sketch.test_complete
#print axioms BGT.Gap.Power.Rotations.Sketch.test_complete
#check BGT.Gap.Power.Rotations.Sketch.flat_bound
#print axioms BGT.Gap.Power.Rotations.Sketch.flat_bound
#check BGT.Gap.Power.Rotations.Sketch.small_fibre_bound
#print axioms BGT.Gap.Power.Rotations.Sketch.small_fibre_bound
#check BGT.Gap.Power.Rotations.Sketch.heavy_fibre
#print axioms BGT.Gap.Power.Rotations.Sketch.heavy_fibre
#check BGT.Gap.Power.Rotations.Sketch.inverse_distance
#print axioms BGT.Gap.Power.Rotations.Sketch.inverse_distance
#check BGT.Gap.Power.Rotations.Sketch.round_injective
#print axioms BGT.Gap.Power.Rotations.Sketch.round_injective
#check BGT.Gap.Power.Rotations.Sketch.fibre_mean
#print axioms BGT.Gap.Power.Rotations.Sketch.fibre_mean
#check BGT.Gap.Power.Rotations.Sketch.bucket_data
#print axioms BGT.Gap.Power.Rotations.Sketch.bucket_data
#check BGT.Gap.Power.Rotations.Sketch.bounded_bucket
#print axioms BGT.Gap.Power.Rotations.Sketch.bounded_bucket
#check BGT.Gap.Power.Rotations.Sketch.mean_ascent
#print axioms BGT.Gap.Power.Rotations.Sketch.mean_ascent
#check BGT.Gap.Power.Rotations.Sketch.Design.middle
#print axioms BGT.Gap.Power.Rotations.Sketch.Design.middle
#check BGT.Gap.Power.Rotations.Sketch.orbit_round
#print axioms BGT.Gap.Power.Rotations.Sketch.orbit_round
#check BGT.Gap.Power.Rotations.Sketch.mean_variance
#print axioms BGT.Gap.Power.Rotations.Sketch.mean_variance
#check BGT.Gap.Power.Rotations.Sketch.half_small
#print axioms BGT.Gap.Power.Rotations.Sketch.half_small
#check BGT.Gap.Power.Rotations.Sketch.half_diameter
#print axioms BGT.Gap.Power.Rotations.Sketch.half_diameter
#check BGT.Gap.Power.Rotations.Sketch.close_bias
#print axioms BGT.Gap.Power.Rotations.Sketch.close_bias
#check BGT.Gap.Power.Rotations.Sketch.Ready.letter_packing
#print axioms BGT.Gap.Power.Rotations.Sketch.Ready.letter_packing
#check BGT.Gap.Power.Rotations.Sketch.product_apart
#print axioms BGT.Gap.Power.Rotations.Sketch.product_apart
#check BGT.Gap.Power.Rotations.Sketch.translate_count
#print axioms BGT.Gap.Power.Rotations.Sketch.translate_count
#check BGT.Gap.Power.Rotations.Sketch.mean_ceiling
#print axioms BGT.Gap.Power.Rotations.Sketch.mean_ceiling
#check BGT.Gap.Power.Rotations.Sketch.odds_gain
#print axioms BGT.Gap.Power.Rotations.Sketch.odds_gain
#check BGT.Gap.Power.Rotations.Sketch.odds_step
#print axioms BGT.Gap.Power.Rotations.Sketch.odds_step
#check BGT.Gap.Power.Rotations.Sketch.score_odds
#print axioms BGT.Gap.Power.Rotations.Sketch.score_odds
#check BGT.Gap.Power.Rotations.Sketch.resolution_cost
#print axioms BGT.Gap.Power.Rotations.Sketch.resolution_cost
#check BGT.Gap.Power.Rotations.Sketch.score_resolution
#print axioms BGT.Gap.Power.Rotations.Sketch.score_resolution
#check BGT.Gap.Power.Rotations.Sketch.ascent_pay
#print axioms BGT.Gap.Power.Rotations.Sketch.ascent_pay
#check BGT.Gap.Power.Rotations.Sketch.Design.ascend
#print axioms BGT.Gap.Power.Rotations.Sketch.Design.ascend
#check BGT.Gap.Power.Rotations.Sketch.charges_id
#print axioms BGT.Gap.Power.Rotations.Sketch.charges_id
#check BGT.Gap.Power.Rotations.Sketch.charges_room
#print axioms BGT.Gap.Power.Rotations.Sketch.charges_room
#check BGT.Gap.Power.Rotations.Sketch.rounds_growth
#print axioms BGT.Gap.Power.Rotations.Sketch.rounds_growth
#check BGT.Gap.Power.Rotations.Sketch.rounds_length
#print axioms BGT.Gap.Power.Rotations.Sketch.rounds_length
#check BGT.Gap.Power.Rotations.Sketch.score_path
#print axioms BGT.Gap.Power.Rotations.Sketch.score_path
#check BGT.Gap.Power.Rotations.Sketch.score_limit
#print axioms BGT.Gap.Power.Rotations.Sketch.score_limit
#check BGT.Gap.Power.Rotations.Sketch.orbit_budget
#print axioms BGT.Gap.Power.Rotations.Sketch.orbit_budget
#check BGT.Gap.Power.Rotations.Sketch.exclude_orbit
#print axioms BGT.Gap.Power.Rotations.Sketch.exclude_orbit
#check BGT.Gap.Power.Rotations.Sketch.no_design
#print axioms BGT.Gap.Power.Rotations.Sketch.no_design
#check BGT.Gap.Power.Rotations.Sketch.rotation_from_orbits
#print axioms BGT.Gap.Power.Rotations.Sketch.rotation_from_orbits
#check BGT.Gap.Power.Rotations.Sketch.gaussian_exclusion
#print axioms BGT.Gap.Power.Rotations.Sketch.gaussian_exclusion
#check BGT.Gap.Power.Rotations.Sketch.scaled_joint
#print axioms BGT.Gap.Power.Rotations.Sketch.scaled_joint
#check BGT.Gap.Power.Rotations.sym_sub
#print axioms BGT.Gap.Power.Rotations.sym_sub
#check BGT.Gap.Power.Rotations.sym_words
#print axioms BGT.Gap.Power.Rotations.sym_words
#check BGT.Gap.Power.Rotations.precision_shrink
#print axioms BGT.Gap.Power.Rotations.precision_shrink
#check BGT.Gap.Power.Rotations.centers_apart
#print axioms BGT.Gap.Power.Rotations.centers_apart
#check BGT.Gap.Power.Rotations.CenterCover.step
#print axioms BGT.Gap.Power.Rotations.CenterCover.step
#check BGT.Gap.Power.Rotations.first_scale
#print axioms BGT.Gap.Power.Rotations.first_scale
#check BGT.Gap.Power.Rotations.find_scale
#print axioms BGT.Gap.Power.Rotations.find_scale
#check BGT.Gap.Power.Rotations.AtScale.next
#print axioms BGT.Gap.Power.Rotations.AtScale.next
#check BGT.Gap.Power.Rotations.AtScale.length
#print axioms BGT.Gap.Power.Rotations.AtScale.length
#check BGT.Gap.Power.Rotations.stage_start
#print axioms BGT.Gap.Power.Rotations.stage_start
#check BGT.Gap.Power.Rotations.stage_fits
#print axioms BGT.Gap.Power.Rotations.stage_fits
#check BGT.Gap.Power.Rotations.stage_advance
#print axioms BGT.Gap.Power.Rotations.stage_advance
#check BGT.Gap.Power.Rotations.AtScale.last
#print axioms BGT.Gap.Power.Rotations.AtScale.last
#check BGT.Gap.Power.Rotations.CenterCover.limit
#print axioms BGT.Gap.Power.Rotations.CenterCover.limit
#check BGT.Gap.Power.Rotations.CenterCover.grow
#print axioms BGT.Gap.Power.Rotations.CenterCover.grow
#check BGT.Gap.Power.Rotations.power_precision
#print axioms BGT.Gap.Power.Rotations.power_precision
#check BGT.Gap.Power.Rotations.upgrade
#print axioms BGT.Gap.Power.Rotations.upgrade
#check BGT.Gap.Power.Rotations.limited_of_expansion
#print axioms BGT.Gap.Power.Rotations.limited_of_expansion
#check BGT.Gap.Power.Rotations.Sketch.Sampling.Pool.const
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.Pool.const
#check BGT.Gap.Power.Rotations.Sketch.Sampling.Pool.add
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.Pool.add
#check BGT.Gap.Power.Rotations.Sketch.Sampling.Pool.sub
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.Pool.sub
#check BGT.Gap.Power.Rotations.Sketch.Sampling.Pool.mul
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.Pool.mul
#check BGT.Gap.Power.Rotations.Sketch.Sampling.Pool.lin
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.Pool.lin
#check BGT.Gap.Power.Rotations.Sketch.Sampling.Pool.left
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.Pool.left
#check BGT.Gap.Power.Rotations.Sketch.Sampling.Pool.right
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.Pool.right
#check BGT.Gap.Power.Rotations.Sketch.Sampling.Pool.mono
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.Pool.mono
#check BGT.Gap.Power.Rotations.Sketch.Sampling.Pool.bound
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.Pool.bound
#check BGT.Gap.Power.Rotations.Sketch.Sampling.Pool.witness
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.Pool.witness
#check BGT.Gap.Power.Rotations.Sketch.Sampling.Pool.swap
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.Pool.swap
#check BGT.Gap.Power.Rotations.Sketch.Sampling.Pool.avg_pair
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.Pool.avg_pair
#check BGT.Gap.Power.Rotations.Sketch.Sampling.Pool.avg_single
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.Pool.avg_single
#check BGT.Gap.Power.Rotations.Sketch.Sampling.Pool.orthogonal
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.Pool.orthogonal
#check BGT.Gap.Power.Rotations.Sketch.Sampling.Pool.centered
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.Pool.centered
#check BGT.Gap.Power.Rotations.Sketch.Sampling.Pool.variance
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.Pool.variance
#check BGT.Gap.Power.Rotations.Sketch.Sampling.Pool.variance_le
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.Pool.variance_le
#check BGT.Gap.Power.Rotations.Sketch.Sampling.draw_zero
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.draw_zero
#check BGT.Gap.Power.Rotations.Sketch.Sampling.draw_succ
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.draw_succ
#check BGT.Gap.Power.Rotations.Sketch.Sampling.Pool.apply
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.Pool.apply
#check BGT.Gap.Power.Rotations.Sketch.Sampling.Pool.star
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.Pool.star
#check BGT.Gap.Power.Rotations.Sketch.Sampling.Centered.on_vec
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.Centered.on_vec
#check BGT.Gap.Power.Rotations.Sketch.Sampling.Centered.star
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.Centered.star
#check BGT.Gap.Power.Rotations.Sketch.Sampling.acc_star
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.acc_star
#check BGT.Gap.Power.Rotations.Sketch.Sampling.Centered.second
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.Centered.second
#check BGT.Gap.Power.Rotations.Sketch.Sampling.Centered.second_le
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.Centered.second_le
#check BGT.Gap.Power.Rotations.Sketch.Sampling.twice_dot
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.twice_dot
#check BGT.Gap.Power.Rotations.Sketch.Sampling.three_square
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.three_square
#check BGT.Gap.Power.Rotations.Sketch.Sampling.gram_step
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.gram_step
#check BGT.Gap.Power.Rotations.Sketch.Sampling.Centered.step
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.Centered.step
#check BGT.Gap.Power.Rotations.Sketch.Sampling.cut_four
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.cut_four
#check BGT.Gap.Power.Rotations.Sketch.Sampling.Centered.extra
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.Centered.extra
#check BGT.Gap.Power.Rotations.Sketch.Sampling.Centered.fourth
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.Centered.fourth
#check BGT.Gap.Power.Rotations.Sketch.Sampling.discrepancy_step
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.discrepancy_step
#check BGT.Gap.Power.Rotations.Sketch.Sampling.expand_error
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.expand_error
#check BGT.Gap.Power.Rotations.Sketch.Sampling.LocalError.step
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.LocalError.step
#check BGT.Gap.Power.Rotations.Sketch.Sampling.iteration_room
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.iteration_room
#check BGT.Gap.Power.Rotations.Sketch.Sampling.LocalError.total
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.LocalError.total
#check BGT.Gap.Power.Rotations.Sketch.Sampling.Pool.scalar
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.Pool.scalar
#check BGT.Gap.Power.Rotations.Sketch.Sampling.Pool.size
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.Pool.size
#check BGT.Gap.Power.Rotations.Sketch.Sampling.Pool.sub_size
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.Pool.sub_size
#check BGT.Gap.Power.Rotations.Sketch.Sampling.Pool.spread
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.Pool.spread
#check BGT.Gap.Power.Rotations.Sketch.Sampling.predict
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.predict
#check BGT.Gap.Power.Rotations.Sketch.Sampling.fibre_score
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.fibre_score
#check BGT.Gap.Power.Rotations.Sketch.Sampling.choose_fibre
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.choose_fibre
#check BGT.Gap.Power.Rotations.Sketch.Sampling.gain_fibre
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.gain_fibre
#check BGT.Gap.Power.Rotations.Sketch.Sampling.Pool.congr
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.Pool.congr
#check BGT.Gap.Power.Rotations.Sketch.Sampling.Preserves.avg
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.Preserves.avg
#check BGT.Gap.Power.Rotations.Sketch.Sampling.zero_mean
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.zero_mean
#check BGT.Gap.Power.Rotations.Sketch.Sampling.Preserves.operate
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.Preserves.operate
#check BGT.Gap.Power.Rotations.Sketch.Sampling.Preserves.center
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.Preserves.center
#check BGT.Gap.Power.Rotations.Sketch.Sampling.Preserves.linear
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.Preserves.linear
#check BGT.Gap.Power.Rotations.Sketch.Sampling.LocalError.fit
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.LocalError.fit
#check BGT.Gap.Power.Rotations.Sketch.Sampling.Preserves.floor
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.Preserves.floor
#check BGT.Gap.Power.Rotations.Sketch.Sampling.floor_total
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.floor_total
#check BGT.Gap.Power.Rotations.Sketch.Sampling.Records.restrict
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.Records.restrict
#check BGT.Gap.Power.Rotations.Sketch.Sampling.Records.step
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.Records.step
#check BGT.Gap.Power.Rotations.Sketch.Sampling.Records.iterate
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.Records.iterate
#check BGT.Gap.Power.Rotations.Sketch.Sampling.Records.count
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.Records.count
#check BGT.Gap.Power.Rotations.Sketch.Sampling.fair_avg
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.fair_avg
#check BGT.Gap.Power.Rotations.Sketch.Sampling.action_iso
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.action_iso
#check BGT.Gap.Power.Rotations.Sketch.Sampling.swap_point
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.swap_point
#check BGT.Gap.Power.Rotations.Sketch.Sampling.action_point
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.action_point
#check BGT.Gap.Power.Rotations.Sketch.Sampling.action_vector
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.action_vector
#check BGT.Gap.Power.Rotations.Sketch.Sampling.vector_sub
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.vector_sub
#check BGT.Gap.Power.Rotations.Sketch.Sampling.vector_eq
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.vector_eq
#check BGT.Gap.Power.Rotations.Sketch.Sampling.defect_expand
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.defect_expand
#check BGT.Gap.Power.Rotations.Sketch.Sampling.defect_inv
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.defect_inv
#check BGT.Gap.Power.Rotations.Sketch.Sampling.defect_symm
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.defect_symm
#check BGT.Gap.Power.Rotations.Sketch.Sampling.defect_right
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.defect_right
#check BGT.Gap.Power.Rotations.Sketch.Sampling.defect_trace
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.defect_trace
#check BGT.Gap.Power.Rotations.Sketch.Sampling.defect_bound
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.defect_bound
#check BGT.Gap.Power.Rotations.Sketch.Sampling.defect_action
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.defect_action
#check BGT.Gap.Power.Rotations.Sketch.Sampling.quarter
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.quarter
#check BGT.Gap.Power.Rotations.Sketch.Sampling.scaled_mean
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.scaled_mean
#check BGT.Gap.Power.Rotations.Sketch.Sampling.mixes_of_design
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.mixes_of_design
#check BGT.Gap.Power.Rotations.Sketch.Sampling.Pool.smul
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.Pool.smul
#check BGT.Gap.Power.Rotations.Sketch.Sampling.defect_sum
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.defect_sum
#check BGT.Gap.Power.Rotations.Sketch.Sampling.coin_vector
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.coin_vector
#check BGT.Gap.Power.Rotations.Sketch.Sampling.drift_formula
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.drift_formula
#check BGT.Gap.Power.Rotations.Sketch.Sampling.signed_defect
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.signed_defect
#check BGT.Gap.Power.Rotations.Sketch.Sampling.multiply_error
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.multiply_error
#check BGT.Gap.Power.Rotations.Sketch.Sampling.noise_value
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.noise_value
#check BGT.Gap.Power.Rotations.Sketch.Sampling.left_vec
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.left_vec
#check BGT.Gap.Power.Rotations.Sketch.Sampling.left_vector
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.left_vector
#check BGT.Gap.Power.Rotations.Sketch.Sampling.signed_drift
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.signed_drift
#check BGT.Gap.Power.Rotations.Sketch.Sampling.signed_error
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.signed_error
#check BGT.Gap.Power.Rotations.Sketch.Sampling.batch_mem
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.batch_mem
#check BGT.Gap.Power.Rotations.Sketch.Sampling.signed_mem
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.signed_mem
#check BGT.Gap.Power.Rotations.Sketch.Sampling.record_net
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.record_net
#check BGT.Gap.Power.Rotations.Sketch.Sampling.inside_shell
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.inside_shell
#check BGT.Gap.Power.Rotations.Sketch.Sampling.partition_step
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.partition_step
#check BGT.Gap.Power.Rotations.Sketch.Sampling.letter_top
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.letter_top
#check BGT.Gap.Power.Rotations.Sketch.Sampling.ladder
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.ladder
#check BGT.Gap.Power.Rotations.Sketch.Sampling.multiplicity_mono
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.multiplicity_mono
#check BGT.Gap.Power.Rotations.Sketch.Sampling.shell_count
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.shell_count
#check BGT.Gap.Power.Rotations.Sketch.Sampling.amplify
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.amplify
#check BGT.Gap.Power.Rotations.Sketch.Sampling.choose_steps
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.choose_steps
#check BGT.Gap.Power.Rotations.Sketch.Sampling.scale_small
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.scale_small
#check BGT.Gap.Power.Rotations.Sketch.Sampling.steps_fit
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.steps_fit
#check BGT.Gap.Power.Rotations.Sketch.Sampling.scale_span
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.scale_span
#check BGT.Gap.Power.Rotations.Sketch.Sampling.shell_factor
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.shell_factor
#check BGT.Gap.Power.Rotations.Sketch.Sampling.full_cost
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.full_cost
#check BGT.Gap.Power.Rotations.Sketch.Sampling.pack_cost
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.pack_cost
#check BGT.Gap.Power.Rotations.Sketch.Sampling.all_scales
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.all_scales
#check BGT.Gap.Power.Rotations.Sketch.Sampling.coarse_ceiling
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.coarse_ceiling
#check BGT.Gap.Power.Rotations.allowance_sum
#print axioms BGT.Gap.Power.Rotations.allowance_sum
#check BGT.Gap.Power.Rotations.enough_loss
#print axioms BGT.Gap.Power.Rotations.enough_loss
#check BGT.Gap.Power.Rotations.Sketch.positive_fraction
#print axioms BGT.Gap.Power.Rotations.Sketch.positive_fraction
#check BGT.Gap.Power.Rotations.Sketch.complex_cell
#print axioms BGT.Gap.Power.Rotations.Sketch.complex_cell
#check BGT.Gap.Power.Rotations.Sketch.paired_sum
#print axioms BGT.Gap.Power.Rotations.Sketch.paired_sum
#check BGT.Gap.Power.Rotations.Sketch.projected_mean
#print axioms BGT.Gap.Power.Rotations.Sketch.projected_mean
#check BGT.Gap.Power.Rotations.Sketch.frame_rank
#print axioms BGT.Gap.Power.Rotations.Sketch.frame_rank
#check BGT.Gap.Power.Rotations.Sketch.rich_row
#print axioms BGT.Gap.Power.Rotations.Sketch.rich_row
#check BGT.Gap.Power.Rotations.Sketch.many_projections
#print axioms BGT.Gap.Power.Rotations.Sketch.many_projections
#check BGT.Gap.Power.Rotations.Sketch.row_total
#print axioms BGT.Gap.Power.Rotations.Sketch.row_total
#check BGT.Gap.Power.Rotations.Sketch.kernel_rows
#print axioms BGT.Gap.Power.Rotations.Sketch.kernel_rows
#check BGT.Gap.Power.Rotations.Sketch.projection_row
#print axioms BGT.Gap.Power.Rotations.Sketch.projection_row
#check BGT.Gap.Power.Rotations.Sketch.rowLoss_pos
#print axioms BGT.Gap.Power.Rotations.Sketch.rowLoss_pos
#check BGT.Gap.Power.Rotations.Sketch.row_afford
#print axioms BGT.Gap.Power.Rotations.Sketch.row_afford
#check BGT.Gap.Power.Rotations.Sketch.row_small
#print axioms BGT.Gap.Power.Rotations.Sketch.row_small
#check BGT.Gap.Power.Rotations.Sketch.row_detect
#print axioms BGT.Gap.Power.Rotations.Sketch.row_detect
#check BGT.Gap.Power.Rotations.Sketch.phase_near
#print axioms BGT.Gap.Power.Rotations.Sketch.phase_near
#check BGT.Gap.Power.Rotations.Sketch.phase_diameter
#print axioms BGT.Gap.Power.Rotations.Sketch.phase_diameter
#check BGT.Gap.Power.Rotations.Sketch.phase_cell
#print axioms BGT.Gap.Power.Rotations.Sketch.phase_cell
#check BGT.Gap.Power.Rotations.Sketch.scalar_part
#print axioms BGT.Gap.Power.Rotations.Sketch.scalar_part
#check BGT.Gap.Power.Rotations.Sketch.anchored_phase
#print axioms BGT.Gap.Power.Rotations.Sketch.anchored_phase
#check BGT.Gap.Power.Rotations.Sketch.concentrated_rows
#print axioms BGT.Gap.Power.Rotations.Sketch.concentrated_rows
#check BGT.Gap.Power.Rotations.Sketch.new_start
#print axioms BGT.Gap.Power.Rotations.Sketch.new_start
#check BGT.Gap.Power.Rotations.Sketch.restart_cost
#print axioms BGT.Gap.Power.Rotations.Sketch.restart_cost
#check BGT.Gap.Power.Rotations.Sketch.odds_threshold
#print axioms BGT.Gap.Power.Rotations.Sketch.odds_threshold
#check BGT.Gap.Power.Rotations.Sketch.windows_fit
#print axioms BGT.Gap.Power.Rotations.Sketch.windows_fit
#check BGT.Gap.Power.Rotations.Sketch.restart_length
#print axioms BGT.Gap.Power.Rotations.Sketch.restart_length
#check BGT.Gap.Power.Rotations.Sketch.two_ascents
#print axioms BGT.Gap.Power.Rotations.Sketch.two_ascents
#check BGT.Gap.Power.Rotations.Sketch.phase_filter
#print axioms BGT.Gap.Power.Rotations.Sketch.phase_filter
#check BGT.Gap.Power.Rotations.Sketch.length_mono
#print axioms BGT.Gap.Power.Rotations.Sketch.length_mono
#check BGT.Gap.Power.Rotations.Sketch.Design.in_window
#print axioms BGT.Gap.Power.Rotations.Sketch.Design.in_window
#check BGT.Gap.Power.Rotations.Sketch.successive_ascents
#print axioms BGT.Gap.Power.Rotations.Sketch.successive_ascents
#check BGT.Gap.Power.certified_relative_endpoint
#print axioms BGT.Gap.Power.certified_relative_endpoint
#check BGT.Gap.Power.certified_relative_upto
#print axioms BGT.Gap.Power.certified_relative_upto
#check BGT.Gap.Power.Ratio.relative_series
#print axioms BGT.Gap.Power.Ratio.relative_series
#check BGT.Gap.Power.Ratio.relative_of_rotation
#print axioms BGT.Gap.Power.Ratio.relative_of_rotation
#check BGT.Gap.Power.Ratio.Result.short
#print axioms BGT.Gap.Power.Ratio.Result.short
#check BGT.Gap.Power.Ratio.RelativeCertificate.growth
#print axioms BGT.Gap.Power.Ratio.RelativeCertificate.growth
#check BGT.Gap.Power.Ratio.RelativeCertificate.simple
#print axioms BGT.Gap.Power.Ratio.RelativeCertificate.simple
#check BGT.Gap.Power.Ratio.RelativeCertificate.growth_between
#print axioms BGT.Gap.Power.Ratio.RelativeCertificate.growth_between
#check BGT.Gap.Power.Ratio.RelativeCertificate.simple_between
#print axioms BGT.Gap.Power.Ratio.RelativeCertificate.simple_between
#check BGT.Gap.Power.Ratio.RelativeCertificate.diameter
#print axioms BGT.Gap.Power.Ratio.RelativeCertificate.diameter
#check BGT.Gap.Power.Ratio.CompleteCertificate.local_orders
#print axioms BGT.Gap.Power.Ratio.CompleteCertificate.local_orders
#check BGT.Gap.Power.Ratio.relative_diameter
#print axioms BGT.Gap.Power.Ratio.relative_diameter
#check BGT.Gap.Power.Ratio.order_cover
#print axioms BGT.Gap.Power.Ratio.order_cover
#check BGT.Gap.Power.Ratio.large_rank
#print axioms BGT.Gap.Power.Ratio.large_rank
#check BGT.Gap.Power.Ratio.split
#print axioms BGT.Gap.Power.Ratio.split
#check BGT.Gap.Power.Ratio.Parameters.ball_return
#print axioms BGT.Gap.Power.Ratio.Parameters.ball_return
#check BGT.Gap.Power.Ratio.Complete.certificate
#print axioms BGT.Gap.Power.Ratio.Complete.certificate
#check BGT.Gap.Power.Ratio.coefficient_spec
#print axioms BGT.Gap.Power.Ratio.coefficient_spec
#check BGT.Gap.Power.Rotations.Sketch.PosFamily.symm
#print axioms BGT.Gap.Power.Rotations.Sketch.PosFamily.symm
#check BGT.Gap.Power.Rotations.Sketch.PosFamily.energy
#print axioms BGT.Gap.Power.Rotations.Sketch.PosFamily.energy
#check BGT.Gap.Power.Rotations.Sketch.PosFamily.attain
#print axioms BGT.Gap.Power.Rotations.Sketch.PosFamily.attain
#check BGT.Gap.Power.Rotations.Sketch.cubic_split
#print axioms BGT.Gap.Power.Rotations.Sketch.cubic_split
#check BGT.Gap.Power.Rotations.Sketch.sum_third
#print axioms BGT.Gap.Power.Rotations.Sketch.sum_third
#check BGT.Gap.Power.Rotations.Sketch.repeated_triples
#print axioms BGT.Gap.Power.Rotations.Sketch.repeated_triples
#check BGT.Gap.Power.Rotations.Sketch.triple_sum_bound
#print axioms BGT.Gap.Power.Rotations.Sketch.triple_sum_bound
#check BGT.Gap.Power.Rotations.Sketch.nearby_total
#print axioms BGT.Gap.Power.Rotations.Sketch.nearby_total
#check BGT.Gap.Power.Rotations.Sketch.overlap_sum
#print axioms BGT.Gap.Power.Rotations.Sketch.overlap_sum
#check BGT.Gap.Power.Rotations.Sketch.overlap_sum_bound
#print axioms BGT.Gap.Power.Rotations.Sketch.overlap_sum_bound
#check BGT.Gap.Power.Rotations.Sketch.exchange_same
#print axioms BGT.Gap.Power.Rotations.Sketch.exchange_same
#check BGT.Gap.Power.Rotations.Sketch.exchange_outside
#print axioms BGT.Gap.Power.Rotations.Sketch.exchange_outside
#check BGT.Gap.Power.Rotations.Sketch.exchange_comm
#print axioms BGT.Gap.Power.Rotations.Sketch.exchange_comm
#check BGT.Gap.Power.Rotations.Sketch.split_cooperates
#print axioms BGT.Gap.Power.Rotations.Sketch.split_cooperates
#check BGT.Gap.Power.Rotations.Sketch.single_cooperates
#print axioms BGT.Gap.Power.Rotations.Sketch.single_cooperates
#check BGT.Gap.Power.Rotations.Sketch.Cooperates.apply
#print axioms BGT.Gap.Power.Rotations.Sketch.Cooperates.apply
#check BGT.Gap.Power.Rotations.Sketch.block_apply
#print axioms BGT.Gap.Power.Rotations.Sketch.block_apply
#check BGT.Gap.Power.Rotations.Sketch.flippedBlock_apply
#print axioms BGT.Gap.Power.Rotations.Sketch.flippedBlock_apply
#check BGT.Gap.Power.Rotations.Sketch.block_row
#print axioms BGT.Gap.Power.Rotations.Sketch.block_row
#check BGT.Gap.Power.Rotations.Sketch.flipped_row
#print axioms BGT.Gap.Power.Rotations.Sketch.flipped_row
#check BGT.Gap.Power.Rotations.Sketch.raw_at
#print axioms BGT.Gap.Power.Rotations.Sketch.raw_at
#check BGT.Gap.Power.Rotations.Sketch.raw_energy
#print axioms BGT.Gap.Power.Rotations.Sketch.raw_energy
#check BGT.Gap.Power.Rotations.Sketch.raw_bound
#print axioms BGT.Gap.Power.Rotations.Sketch.raw_bound
#check BGT.Gap.Power.Rotations.Sketch.raw_small
#print axioms BGT.Gap.Power.Rotations.Sketch.raw_small
#check BGT.Gap.Power.Rotations.Sketch.raw_square
#print axioms BGT.Gap.Power.Rotations.Sketch.raw_square
#check BGT.Gap.Power.Rotations.Sketch.bilinear_cap
#print axioms BGT.Gap.Power.Rotations.Sketch.bilinear_cap
#check BGT.Gap.Power.Rotations.Sketch.rows_energy
#print axioms BGT.Gap.Power.Rotations.Sketch.rows_energy
#check BGT.Gap.Power.Rotations.Sketch.sum_first
#print axioms BGT.Gap.Power.Rotations.Sketch.sum_first
#check BGT.Gap.Power.Rotations.Sketch.flipped_norm
#print axioms BGT.Gap.Power.Rotations.Sketch.flipped_norm
#check BGT.Gap.Power.Rotations.Sketch.reframe_pair
#print axioms BGT.Gap.Power.Rotations.Sketch.reframe_pair
#check BGT.Gap.Power.Rotations.Sketch.reframe_action
#print axioms BGT.Gap.Power.Rotations.Sketch.reframe_action
#check BGT.Gap.Power.Rotations.Sketch.block_form
#print axioms BGT.Gap.Power.Rotations.Sketch.block_form
#check BGT.Gap.Power.Rotations.Sketch.block_symm
#print axioms BGT.Gap.Power.Rotations.Sketch.block_symm
#check BGT.Gap.Power.Rotations.Sketch.block_positive
#print axioms BGT.Gap.Power.Rotations.Sketch.block_positive
#check BGT.Gap.Power.Rotations.Sketch.block_square
#print axioms BGT.Gap.Power.Rotations.Sketch.block_square
#check BGT.Gap.Power.Rotations.Sketch.place_apply
#print axioms BGT.Gap.Power.Rotations.Sketch.place_apply
#check BGT.Gap.Power.Rotations.Sketch.place_expand
#print axioms BGT.Gap.Power.Rotations.Sketch.place_expand
#check BGT.Gap.Power.Rotations.Sketch.place_energy
#print axioms BGT.Gap.Power.Rotations.Sketch.place_energy
#check BGT.Gap.Power.Rotations.Sketch.Reverses.bound
#print axioms BGT.Gap.Power.Rotations.Sketch.Reverses.bound
#check BGT.Gap.Power.Rotations.Sketch.reverse_pair
#print axioms BGT.Gap.Power.Rotations.Sketch.reverse_pair
#check BGT.Gap.Power.Rotations.Sketch.reverse_triple
#print axioms BGT.Gap.Power.Rotations.Sketch.reverse_triple
#check BGT.Gap.Power.Rotations.Sketch.tile_total
#print axioms BGT.Gap.Power.Rotations.Sketch.tile_total
#check BGT.Gap.Power.Rotations.Sketch.tile_purity
#print axioms BGT.Gap.Power.Rotations.Sketch.tile_purity
#check BGT.Gap.Power.Rotations.Sketch.block_purity
#print axioms BGT.Gap.Power.Rotations.Sketch.block_purity
#check BGT.Gap.Power.Rotations.Sketch.block_family
#print axioms BGT.Gap.Power.Rotations.Sketch.block_family
#check BGT.Gap.Power.Rotations.Sketch.one_family
#print axioms BGT.Gap.Power.Rotations.Sketch.one_family
#check BGT.Gap.Power.Rotations.Sketch.bounded_test
#print axioms BGT.Gap.Power.Rotations.Sketch.bounded_test
#check BGT.Gap.Power.Rotations.Sketch.flipped_cap
#print axioms BGT.Gap.Power.Rotations.Sketch.flipped_cap
#check BGT.Gap.Power.Rotations.Sketch.pair_cap
#print axioms BGT.Gap.Power.Rotations.Sketch.pair_cap
#check BGT.Gap.Power.Rotations.Sketch.triple_cap
#print axioms BGT.Gap.Power.Rotations.Sketch.triple_cap
#check BGT.Gap.Power.Rotations.Sketch.meets_sym
#print axioms BGT.Gap.Power.Rotations.Sketch.meets_sym
#check BGT.Gap.Power.Rotations.Sketch.far_disjoint
#print axioms BGT.Gap.Power.Rotations.Sketch.far_disjoint
#check BGT.Gap.Power.Rotations.Sketch.slot_pair_count
#print axioms BGT.Gap.Power.Rotations.Sketch.slot_pair_count
#check BGT.Gap.Power.Rotations.Sketch.pair_at
#print axioms BGT.Gap.Power.Rotations.Sketch.pair_at
#check BGT.Gap.Power.Rotations.Sketch.meets_count
#print axioms BGT.Gap.Power.Rotations.Sketch.meets_count
#check BGT.Gap.Power.Rotations.Sketch.tested_sum
#print axioms BGT.Gap.Power.Rotations.Sketch.tested_sum
#check BGT.Gap.Power.Rotations.Sketch.rows_small
#print axioms BGT.Gap.Power.Rotations.Sketch.rows_small
#check BGT.Gap.Power.Rotations.Sketch.purity_one_total
#print axioms BGT.Gap.Power.Rotations.Sketch.purity_one_total
#check BGT.Gap.Power.Rotations.Sketch.purity_two_total
#print axioms BGT.Gap.Power.Rotations.Sketch.purity_two_total
#check BGT.Gap.Power.Rotations.Sketch.tail_total
#print axioms BGT.Gap.Power.Rotations.Sketch.tail_total
#check BGT.Gap.Power.Rotations.Sketch.order_part
#print axioms BGT.Gap.Power.Rotations.Sketch.order_part
#check BGT.Gap.Power.Rotations.Sketch.order_sum
#print axioms BGT.Gap.Power.Rotations.Sketch.order_sum
#check BGT.Gap.Power.Rotations.Sketch.second_piece
#print axioms BGT.Gap.Power.Rotations.Sketch.second_piece
#check BGT.Gap.Power.Rotations.Sketch.ordered_variance
#print axioms BGT.Gap.Power.Rotations.Sketch.ordered_variance
#check BGT.Gap.Power.Rotations.Sketch.cubic_room
#print axioms BGT.Gap.Power.Rotations.Sketch.cubic_room
#check BGT.Gap.Power.Rotations.Sketch.square_room
#print axioms BGT.Gap.Power.Rotations.Sketch.square_room
#check BGT.Gap.Power.Rotations.Sketch.tight_lists
#print axioms BGT.Gap.Power.Rotations.Sketch.tight_lists
#check BGT.Gap.Power.Rotations.Sketch.slot_power
#print axioms BGT.Gap.Power.Rotations.Sketch.slot_power
#check BGT.Gap.Power.Rotations.Sketch.read_price
#print axioms BGT.Gap.Power.Rotations.Sketch.read_price
#check BGT.Gap.Power.Rotations.Sketch.scaledErrors_nonneg
#print axioms BGT.Gap.Power.Rotations.Sketch.scaledErrors_nonneg
#check BGT.Gap.Power.Rotations.Sketch.scaledErrors_mean
#print axioms BGT.Gap.Power.Rotations.Sketch.scaledErrors_mean
#check BGT.Gap.Power.Rotations.Sketch.one_atom_pair
#print axioms BGT.Gap.Power.Rotations.Sketch.one_atom_pair
#check BGT.Gap.Power.Rotations.Sketch.read_errors
#print axioms BGT.Gap.Power.Rotations.Sketch.read_errors
#check BGT.Gap.Power.Rotations.Sketch.samplingScale_one
#print axioms BGT.Gap.Power.Rotations.Sketch.samplingScale_one
#check BGT.Gap.Power.Rotations.Sketch.samplingScale_identity
#print axioms BGT.Gap.Power.Rotations.Sketch.samplingScale_identity
#check BGT.Gap.Power.Rotations.Sketch.cubic_scale
#print axioms BGT.Gap.Power.Rotations.Sketch.cubic_scale
#check BGT.Gap.Power.Rotations.Sketch.sample_inflate
#print axioms BGT.Gap.Power.Rotations.Sketch.sample_inflate
#check BGT.Gap.Power.Rotations.Sketch.scale_cancel
#print axioms BGT.Gap.Power.Rotations.Sketch.scale_cancel
#check BGT.Gap.Power.Rotations.Sketch.entry_row
#print axioms BGT.Gap.Power.Rotations.Sketch.entry_row
#check BGT.Gap.Power.Rotations.Sketch.rank_mass
#print axioms BGT.Gap.Power.Rotations.Sketch.rank_mass
#check BGT.Gap.Power.Rotations.Sketch.skew_mass
#print axioms BGT.Gap.Power.Rotations.Sketch.skew_mass
#check BGT.Gap.Power.Rotations.Sketch.collect_double
#print axioms BGT.Gap.Power.Rotations.Sketch.collect_double
#check BGT.Gap.Power.Rotations.Sketch.skew_rule
#print axioms BGT.Gap.Power.Rotations.Sketch.skew_rule
#check BGT.Gap.Power.Rotations.Sketch.loop_collected
#print axioms BGT.Gap.Power.Rotations.Sketch.loop_collected
#check BGT.Gap.Power.Rotations.Sketch.collected_budget
#print axioms BGT.Gap.Power.Rotations.Sketch.collected_budget
#check BGT.Gap.Power.Rotations.Sketch.collected_stride
#print axioms BGT.Gap.Power.Rotations.Sketch.collected_stride
#check BGT.Gap.Power.Rotations.Sketch.sharp_loop_square
#print axioms BGT.Gap.Power.Rotations.Sketch.sharp_loop_square
#check BGT.Gap.Power.Rotations.Sketch.rank_discount
#print axioms BGT.Gap.Power.Rotations.Sketch.rank_discount
#check BGT.Gap.Power.Rotations.Sketch.discounted_cost
#print axioms BGT.Gap.Power.Rotations.Sketch.discounted_cost
#check BGT.Gap.Power.Rotations.Sketch.fast_expectation
#print axioms BGT.Gap.Power.Rotations.Sketch.fast_expectation
#check BGT.Gap.Power.Rotations.Sketch.moved_refined
#print axioms BGT.Gap.Power.Rotations.Sketch.moved_refined
#check BGT.Gap.Power.Rotations.Sketch.seen_complement
#print axioms BGT.Gap.Power.Rotations.Sketch.seen_complement
#check BGT.Gap.Power.Rotations.Sketch.two_sides
#print axioms BGT.Gap.Power.Rotations.Sketch.two_sides
#check BGT.Gap.Power.Rotations.Sketch.anchored_motion
#print axioms BGT.Gap.Power.Rotations.Sketch.anchored_motion
#check BGT.Gap.Power.Rotations.Sketch.compression_cost
#print axioms BGT.Gap.Power.Rotations.Sketch.compression_cost
#check BGT.Gap.Power.Rotations.Sketch.compression_projected
#print axioms BGT.Gap.Power.Rotations.Sketch.compression_projected
#check BGT.Gap.Power.Rotations.Sketch.compression_triangle
#print axioms BGT.Gap.Power.Rotations.Sketch.compression_triangle
#check BGT.Gap.Power.Rotations.Sketch.compressed_recovery
#print axioms BGT.Gap.Power.Rotations.Sketch.compressed_recovery
#check BGT.Gap.Power.Rotations.Sketch.small_anchored_square
#print axioms BGT.Gap.Power.Rotations.Sketch.small_anchored_square
#check BGT.Gap.Power.Rotations.Sketch.anchor_square_budget
#print axioms BGT.Gap.Power.Rotations.Sketch.anchor_square_budget
#check BGT.Gap.Power.Rotations.Sketch.cooperates_common
#print axioms BGT.Gap.Power.Rotations.Sketch.cooperates_common
#check BGT.Gap.Power.Rotations.Sketch.cooperates_west
#print axioms BGT.Gap.Power.Rotations.Sketch.cooperates_west
#check BGT.Gap.Power.Rotations.Sketch.cooperates_east
#print axioms BGT.Gap.Power.Rotations.Sketch.cooperates_east
#check BGT.Gap.Power.Rotations.Sketch.mixed_cauchy
#print axioms BGT.Gap.Power.Rotations.Sketch.mixed_cauchy
#check BGT.Gap.Power.Rotations.Sketch.crossing
#print axioms BGT.Gap.Power.Rotations.Sketch.crossing
#check BGT.Gap.Power.Rotations.Sketch.reduceRow_def
#print axioms BGT.Gap.Power.Rotations.Sketch.reduceRow_def
#check BGT.Gap.Power.Rotations.Sketch.reduced_row
#print axioms BGT.Gap.Power.Rotations.Sketch.reduced_row
#check BGT.Gap.Power.Rotations.Sketch.reduced_energy
#print axioms BGT.Gap.Power.Rotations.Sketch.reduced_energy
#check BGT.Gap.Power.Rotations.Sketch.overlap_mass
#print axioms BGT.Gap.Power.Rotations.Sketch.overlap_mass
#check BGT.Gap.Power.Rotations.Sketch.mixGram_sq
#print axioms BGT.Gap.Power.Rotations.Sketch.mixGram_sq
#check BGT.Gap.Power.Rotations.Sketch.cross_one
#print axioms BGT.Gap.Power.Rotations.Sketch.cross_one
#check BGT.Gap.Power.Rotations.Sketch.cross_all
#print axioms BGT.Gap.Power.Rotations.Sketch.cross_all
#check BGT.Gap.Power.Rotations.Sketch.crossed_blocks
#print axioms BGT.Gap.Power.Rotations.Sketch.crossed_blocks
#check BGT.Gap.Power.Rotations.Sketch.meet_eq_one
#print axioms BGT.Gap.Power.Rotations.Sketch.meet_eq_one
#check BGT.Gap.Power.Rotations.Sketch.family_test
#print axioms BGT.Gap.Power.Rotations.Sketch.family_test
#check BGT.Gap.Power.Rotations.Sketch.meet_cap
#print axioms BGT.Gap.Power.Rotations.Sketch.meet_cap
#check BGT.Gap.Power.Rotations.Sketch.partial_overlap
#print axioms BGT.Gap.Power.Rotations.Sketch.partial_overlap
#check BGT.Gap.Power.Rotations.Sketch.neighbor_bound
#print axioms BGT.Gap.Power.Rotations.Sketch.neighbor_bound
#check BGT.Gap.Power.Rotations.Sketch.purity_two_sharp
#print axioms BGT.Gap.Power.Rotations.Sketch.purity_two_sharp
#check BGT.Gap.Power.Rotations.Sketch.late_selection
#print axioms BGT.Gap.Power.Rotations.Sketch.late_selection
#check BGT.Gap.Power.Rotations.Sketch.roomy_geometric
#print axioms BGT.Gap.Power.Rotations.Sketch.roomy_geometric
#check BGT.Gap.Power.Rotations.Sketch.slack_width
#print axioms BGT.Gap.Power.Rotations.Sketch.slack_width
#check BGT.Gap.Power.Rotations.Sketch.late_packing
#print axioms BGT.Gap.Power.Rotations.Sketch.late_packing
#check BGT.Gap.Power.Rotations.Sketch.fixed_grow
#print axioms BGT.Gap.Power.Rotations.Sketch.fixed_grow
#check BGT.Gap.Power.Rotations.Sketch.fixed_upgrade
#print axioms BGT.Gap.Power.Rotations.Sketch.fixed_upgrade
#check BGT.Gap.Power.Rotations.Sketch.late_fit
#print axioms BGT.Gap.Power.Rotations.Sketch.late_fit
#check BGT.Gap.Power.Rotations.Sketch.depth_fit
#print axioms BGT.Gap.Power.Rotations.Sketch.depth_fit
#check BGT.Gap.Power.Rotations.Sketch.depth_cost
#print axioms BGT.Gap.Power.Rotations.Sketch.depth_cost
#check BGT.Gap.Power.Rotations.Sketch.geometric_floor
#print axioms BGT.Gap.Power.Rotations.Sketch.geometric_floor
#check BGT.Gap.Power.Rotations.Sketch.stage_floor
#print axioms BGT.Gap.Power.Rotations.Sketch.stage_floor
#check BGT.Gap.Power.Rotations.Sketch.sharp_square
#print axioms BGT.Gap.Power.Rotations.Sketch.sharp_square
#check BGT.Gap.Power.Rotations.Sketch.sharp_lists
#print axioms BGT.Gap.Power.Rotations.Sketch.sharp_lists
#check BGT.Gap.Power.Rotations.Sketch.tilted_bound
#print axioms BGT.Gap.Power.Rotations.Sketch.tilted_bound
#check BGT.Gap.Power.Rotations.Sketch.tilted_apply
#print axioms BGT.Gap.Power.Rotations.Sketch.tilted_apply
#check BGT.Gap.Power.Rotations.Sketch.tilted_change
#print axioms BGT.Gap.Power.Rotations.Sketch.tilted_change
#check BGT.Gap.Power.Rotations.Sketch.tilted_shift
#print axioms BGT.Gap.Power.Rotations.Sketch.tilted_shift
#check BGT.Gap.Power.Rotations.Sketch.tilted_mean
#print axioms BGT.Gap.Power.Rotations.Sketch.tilted_mean
#check BGT.Gap.Power.Rotations.Sketch.tilted_fix
#print axioms BGT.Gap.Power.Rotations.Sketch.tilted_fix
#check BGT.Gap.Power.Rotations.Sketch.tilted_symmetric
#print axioms BGT.Gap.Power.Rotations.Sketch.tilted_symmetric
#check BGT.Gap.Power.Rotations.Sketch.tilted_mean_norm
#print axioms BGT.Gap.Power.Rotations.Sketch.tilted_mean_norm
#check BGT.Gap.Power.Rotations.Sketch.tilted_inner
#print axioms BGT.Gap.Power.Rotations.Sketch.tilted_inner
#check BGT.Gap.Power.Rotations.Sketch.tilted_test
#print axioms BGT.Gap.Power.Rotations.Sketch.tilted_test
#check BGT.Gap.Power.Rotations.Sketch.tilted_rank
#print axioms BGT.Gap.Power.Rotations.Sketch.tilted_rank
#check BGT.Gap.Power.Rotations.Sketch.tilted_average
#print axioms BGT.Gap.Power.Rotations.Sketch.tilted_average
#check BGT.Gap.Power.Rotations.Sketch.tilt_unit
#print axioms BGT.Gap.Power.Rotations.Sketch.tilt_unit
#check BGT.Gap.Power.Rotations.Sketch.tilt_linear
#print axioms BGT.Gap.Power.Rotations.Sketch.tilt_linear
#check BGT.Gap.Power.Rotations.Sketch.tilt_effect
#print axioms BGT.Gap.Power.Rotations.Sketch.tilt_effect
#check BGT.Gap.Power.Rotations.Sketch.tilt_mean_effect
#print axioms BGT.Gap.Power.Rotations.Sketch.tilt_mean_effect
#check BGT.Gap.Power.Rotations.Sketch.retention_rate
#print axioms BGT.Gap.Power.Rotations.Sketch.retention_rate
#check BGT.Gap.Power.Rotations.Sketch.short_min
#print axioms BGT.Gap.Power.Rotations.Sketch.short_min
#check BGT.Gap.Power.Rotations.Sketch.drop_projection
#print axioms BGT.Gap.Power.Rotations.Sketch.drop_projection
#check BGT.Gap.Power.Rotations.Sketch.turn_positive
#print axioms BGT.Gap.Power.Rotations.Sketch.turn_positive
#check BGT.Gap.Power.Rotations.Sketch.turn_box
#print axioms BGT.Gap.Power.Rotations.Sketch.turn_box
#check BGT.Gap.Power.Rotations.Sketch.turn_fee
#print axioms BGT.Gap.Power.Rotations.Sketch.turn_fee
#check BGT.Gap.Power.Rotations.Sketch.turn_integer
#print axioms BGT.Gap.Power.Rotations.Sketch.turn_integer
#check BGT.Gap.Power.Rotations.Sketch.turn_length
#print axioms BGT.Gap.Power.Rotations.Sketch.turn_length
#check BGT.Gap.Power.Rotations.Sketch.turn_tiny
#print axioms BGT.Gap.Power.Rotations.Sketch.turn_tiny
#check BGT.Gap.Power.Rotations.Sketch.turn_short_move
#print axioms BGT.Gap.Power.Rotations.Sketch.turn_short_move
#check BGT.Gap.Power.Rotations.Sketch.coarse_scalar_cut
#print axioms BGT.Gap.Power.Rotations.Sketch.coarse_scalar_cut
#check BGT.Gap.Power.Rotations.Sketch.turn_law
#print axioms BGT.Gap.Power.Rotations.Sketch.turn_law
#check BGT.Gap.Power.Rotations.Sketch.tilt_allowance
#print axioms BGT.Gap.Power.Rotations.Sketch.tilt_allowance
#check BGT.Gap.Power.Rotations.Sketch.tilt_price
#print axioms BGT.Gap.Power.Rotations.Sketch.tilt_price
#check BGT.Gap.Power.Rotations.Sketch.auxiliary_drops
#print axioms BGT.Gap.Power.Rotations.Sketch.auxiliary_drops
#check BGT.Gap.Power.Rotations.Sketch.TracksTest.product
#print axioms BGT.Gap.Power.Rotations.Sketch.TracksTest.product
#check BGT.Gap.Power.Rotations.Sketch.TracksTest.inverse
#print axioms BGT.Gap.Power.Rotations.Sketch.TracksTest.inverse
#check BGT.Gap.Power.Rotations.Sketch.test_power
#print axioms BGT.Gap.Power.Rotations.Sketch.test_power
#check BGT.Gap.Power.Rotations.Sketch.test_shift
#print axioms BGT.Gap.Power.Rotations.Sketch.test_shift
#check BGT.Gap.Power.Rotations.Sketch.freeze_right
#print axioms BGT.Gap.Power.Rotations.Sketch.freeze_right
#check BGT.Gap.Power.Rotations.Sketch.rotated_cell
#print axioms BGT.Gap.Power.Rotations.Sketch.rotated_cell
#check BGT.Gap.Power.Rotations.Sketch.tilt_discard
#print axioms BGT.Gap.Power.Rotations.Sketch.tilt_discard
#check BGT.Gap.Power.Rotations.Sketch.moved_fine
#print axioms BGT.Gap.Power.Rotations.Sketch.moved_fine
#check BGT.Gap.Power.Rotations.Sketch.seen_fine
#print axioms BGT.Gap.Power.Rotations.Sketch.seen_fine
#check BGT.Gap.Power.Rotations.Sketch.turn_fine
#print axioms BGT.Gap.Power.Rotations.Sketch.turn_fine
#check BGT.Gap.Power.Rotations.Sketch.cell_difference
#print axioms BGT.Gap.Power.Rotations.Sketch.cell_difference
#check BGT.Gap.Power.Rotations.Sketch.turn_triangle
#print axioms BGT.Gap.Power.Rotations.Sketch.turn_triangle
#check BGT.Gap.Power.Rotations.Sketch.repeat_cells
#print axioms BGT.Gap.Power.Rotations.Sketch.repeat_cells
#check BGT.Gap.Power.Rotations.Sketch.tilt_gram
#print axioms BGT.Gap.Power.Rotations.Sketch.tilt_gram
#check BGT.Gap.Power.Rotations.Sketch.tilt_gram_symm
#print axioms BGT.Gap.Power.Rotations.Sketch.tilt_gram_symm
#check BGT.Gap.Power.Rotations.Sketch.turn_spectrum
#print axioms BGT.Gap.Power.Rotations.Sketch.turn_spectrum
#check BGT.Gap.Power.Rotations.Sketch.turned_recovery
#print axioms BGT.Gap.Power.Rotations.Sketch.turned_recovery
#check BGT.Gap.Power.Rotations.Sketch.turned_square
#print axioms BGT.Gap.Power.Rotations.Sketch.turned_square
#check BGT.Gap.Power.Rotations.Sketch.turn_cover
#print axioms BGT.Gap.Power.Rotations.Sketch.turn_cover
#check BGT.Gap.Power.Rotations.Sketch.turned_price
#print axioms BGT.Gap.Power.Rotations.Sketch.turned_price
#check BGT.Gap.Power.Rotations.Sketch.screen_bound
#print axioms BGT.Gap.Power.Rotations.Sketch.screen_bound
#check BGT.Gap.Power.Rotations.Sketch.screened_diff
#print axioms BGT.Gap.Power.Rotations.Sketch.screened_diff
#check BGT.Gap.Power.Rotations.Sketch.shielded_rule
#print axioms BGT.Gap.Power.Rotations.Sketch.shielded_rule
#check BGT.Gap.Power.Rotations.Sketch.shielded_collected
#print axioms BGT.Gap.Power.Rotations.Sketch.shielded_collected
#check BGT.Gap.Power.Rotations.Sketch.shielded_loop_square
#print axioms BGT.Gap.Power.Rotations.Sketch.shielded_loop_square
#check BGT.Gap.Power.Rotations.Sketch.shielded_expectation
#print axioms BGT.Gap.Power.Rotations.Sketch.shielded_expectation
#check BGT.Gap.Power.Rotations.Sketch.shielded_scaled
#print axioms BGT.Gap.Power.Rotations.Sketch.shielded_scaled
#check BGT.Gap.Power.Rotations.Sketch.unit_entry
#print axioms BGT.Gap.Power.Rotations.Sketch.unit_entry
#check BGT.Gap.Power.Rotations.Sketch.unit_raw
#print axioms BGT.Gap.Power.Rotations.Sketch.unit_raw
#check BGT.Gap.Power.Rotations.Sketch.unit_action
#print axioms BGT.Gap.Power.Rotations.Sketch.unit_action
#check BGT.Gap.Power.Rotations.Sketch.comm_unit
#print axioms BGT.Gap.Power.Rotations.Sketch.comm_unit
#check BGT.Gap.Power.Rotations.Sketch.mixed_entry
#print axioms BGT.Gap.Power.Rotations.Sketch.mixed_entry
#check BGT.Gap.Power.Rotations.Sketch.pair_change_sum
#print axioms BGT.Gap.Power.Rotations.Sketch.pair_change_sum
#check BGT.Gap.Power.Rotations.Sketch.two_trace_change
#print axioms BGT.Gap.Power.Rotations.Sketch.two_trace_change
#check BGT.Gap.Power.Rotations.Sketch.screen_pair
#print axioms BGT.Gap.Power.Rotations.Sketch.screen_pair
#check BGT.Gap.Power.Rotations.Sketch.StepMeets.early
#print axioms BGT.Gap.Power.Rotations.Sketch.StepMeets.early
#check BGT.Gap.Power.Rotations.Sketch.StepMeets.triangular
#print axioms BGT.Gap.Power.Rotations.Sketch.StepMeets.triangular
#check BGT.Gap.Power.Rotations.Sketch.mixed_tail_power
#print axioms BGT.Gap.Power.Rotations.Sketch.mixed_tail_power
#check BGT.Gap.Power.Rotations.Sketch.tight_step
#print axioms BGT.Gap.Power.Rotations.Sketch.tight_step
#check BGT.Gap.Power.Rotations.Sketch.MixedWithin.step_local
#print axioms BGT.Gap.Power.Rotations.Sketch.MixedWithin.step_local
#check BGT.Gap.Power.Rotations.Sketch.local_recursion
#print axioms BGT.Gap.Power.Rotations.Sketch.local_recursion
#check BGT.Gap.Power.Rotations.Sketch.local_summable
#print axioms BGT.Gap.Power.Rotations.Sketch.local_summable
#check BGT.Gap.Power.Rotations.Sketch.small_mix
#print axioms BGT.Gap.Power.Rotations.Sketch.small_mix
#check BGT.Gap.Power.Rotations.Sketch.local_commutator_tail
#print axioms BGT.Gap.Power.Rotations.Sketch.local_commutator_tail
#check BGT.Gap.Power.Rotations.Sketch.local_commutator_step
#print axioms BGT.Gap.Power.Rotations.Sketch.local_commutator_step
#check BGT.Gap.Power.Rotations.Sketch.local_mixed_product
#print axioms BGT.Gap.Power.Rotations.Sketch.local_mixed_product
#check BGT.Gap.Power.Rotations.Sketch.screen_cost
#print axioms BGT.Gap.Power.Rotations.Sketch.screen_cost
#check BGT.Gap.Power.Rotations.Sketch.screen_loop
#print axioms BGT.Gap.Power.Rotations.Sketch.screen_loop
#check BGT.Gap.Power.Rotations.Sketch.small_tail_one
#print axioms BGT.Gap.Power.Rotations.Sketch.small_tail_one
#check BGT.Gap.Power.Rotations.Sketch.small_rows
#print axioms BGT.Gap.Power.Rotations.Sketch.small_rows
#check BGT.Gap.Power.Rotations.Sketch.head_tail
#print axioms BGT.Gap.Power.Rotations.Sketch.head_tail
#check BGT.Gap.Power.Rotations.Sketch.screen_row
#print axioms BGT.Gap.Power.Rotations.Sketch.screen_row
#check BGT.Gap.Power.Rotations.Sketch.screened_coordinate
#print axioms BGT.Gap.Power.Rotations.Sketch.screened_coordinate
#check BGT.Gap.Power.Rotations.Sketch.screened_meets
#print axioms BGT.Gap.Power.Rotations.Sketch.screened_meets
#check BGT.Gap.Power.Rotations.Sketch.shielded_joint
#print axioms BGT.Gap.Power.Rotations.Sketch.shielded_joint
#check BGT.Gap.Power.Rotations.Sketch.screen_budget
#print axioms BGT.Gap.Power.Rotations.Sketch.screen_budget
#check BGT.Gap.Power.Rotations.Sketch.Design.shielded
#print axioms BGT.Gap.Power.Rotations.Sketch.Design.shielded
#check BGT.Gap.Power.Rotations.Sketch.updating_sum
#print axioms BGT.Gap.Power.Rotations.Sketch.updating_sum
#check BGT.Gap.Power.Rotations.Sketch.tail_update
#print axioms BGT.Gap.Power.Rotations.Sketch.tail_update
#check BGT.Gap.Power.Rotations.Sketch.fiber_tail_energy
#print axioms BGT.Gap.Power.Rotations.Sketch.fiber_tail_energy
#check BGT.Gap.Power.Rotations.Sketch.update_twice
#print axioms BGT.Gap.Power.Rotations.Sketch.update_twice
#check BGT.Gap.Power.Rotations.Sketch.fiber_gram
#print axioms BGT.Gap.Power.Rotations.Sketch.fiber_gram
#check BGT.Gap.Power.Rotations.Sketch.column_gram_bound
#print axioms BGT.Gap.Power.Rotations.Sketch.column_gram_bound
#check BGT.Gap.Power.Rotations.Sketch.exact_slot_cross
#print axioms BGT.Gap.Power.Rotations.Sketch.exact_slot_cross
#check BGT.Gap.Power.Rotations.Sketch.project_insert
#print axioms BGT.Gap.Power.Rotations.Sketch.project_insert
#check BGT.Gap.Power.Rotations.Sketch.projected_norm
#print axioms BGT.Gap.Power.Rotations.Sketch.projected_norm
#check BGT.Gap.Power.Rotations.Sketch.projected_piece
#print axioms BGT.Gap.Power.Rotations.Sketch.projected_piece
#check BGT.Gap.Power.Rotations.Sketch.grouped_cost
#print axioms BGT.Gap.Power.Rotations.Sketch.grouped_cost
#check BGT.Gap.Power.Rotations.Sketch.grouped_rank
#print axioms BGT.Gap.Power.Rotations.Sketch.grouped_rank
#check BGT.Gap.Power.Rotations.Sketch.StableSpread.return_bound
#print axioms BGT.Gap.Power.Rotations.Sketch.StableSpread.return_bound
#check BGT.Gap.Power.Rotations.Sketch.StableSpread.return_flat
#print axioms BGT.Gap.Power.Rotations.Sketch.StableSpread.return_flat
#check BGT.Gap.Power.Rotations.Sketch.square_energy
#print axioms BGT.Gap.Power.Rotations.Sketch.square_energy
#check BGT.Gap.Power.Rotations.Sketch.single_projected
#print axioms BGT.Gap.Power.Rotations.Sketch.single_projected
#check BGT.Gap.Power.Rotations.Sketch.first_finite_sum
#print axioms BGT.Gap.Power.Rotations.Sketch.first_finite_sum
#check BGT.Gap.Power.Rotations.Sketch.insertion_rank
#print axioms BGT.Gap.Power.Rotations.Sketch.insertion_rank
#check BGT.Gap.Power.Rotations.Sketch.assembly_protected
#print axioms BGT.Gap.Power.Rotations.Sketch.assembly_protected
#check BGT.Gap.Power.Rotations.Sketch.reverse_four
#print axioms BGT.Gap.Power.Rotations.Sketch.reverse_four
#check BGT.Gap.Power.Rotations.Sketch.four_cap
#print axioms BGT.Gap.Power.Rotations.Sketch.four_cap
#check BGT.Gap.Power.Rotations.Sketch.bisect_vectors
#print axioms BGT.Gap.Power.Rotations.Sketch.bisect_vectors
#check BGT.Gap.Power.Rotations.Sketch.balance_half
#print axioms BGT.Gap.Power.Rotations.Sketch.balance_half
#check BGT.Gap.Power.Rotations.Sketch.split_action
#print axioms BGT.Gap.Power.Rotations.Sketch.split_action
#check BGT.Gap.Power.Rotations.Sketch.quarter_action
#print axioms BGT.Gap.Power.Rotations.Sketch.quarter_action
#check BGT.Gap.Power.Rotations.Sketch.PosFamily.portion
#print axioms BGT.Gap.Power.Rotations.Sketch.PosFamily.portion
#check BGT.Gap.Power.Rotations.Sketch.quarter_next
#print axioms BGT.Gap.Power.Rotations.Sketch.quarter_next
#check BGT.Gap.Power.Rotations.Sketch.quarter_product
#print axioms BGT.Gap.Power.Rotations.Sketch.quarter_product
#check BGT.Gap.Power.Rotations.Sketch.disjoint_quartets
#print axioms BGT.Gap.Power.Rotations.Sketch.disjoint_quartets
#check BGT.Gap.Power.Rotations.Sketch.quartic_sum_bound
#print axioms BGT.Gap.Power.Rotations.Sketch.quartic_sum_bound
#check BGT.Gap.Power.Rotations.Sketch.quartic_room
#print axioms BGT.Gap.Power.Rotations.Sketch.quartic_room
#check BGT.Gap.Power.Rotations.Sketch.purity_one_quartic
#print axioms BGT.Gap.Power.Rotations.Sketch.purity_one_quartic
#check BGT.Gap.Power.Rotations.Sketch.triple_meets_sym
#print axioms BGT.Gap.Power.Rotations.Sketch.triple_meets_sym
#check BGT.Gap.Power.Rotations.Sketch.triple_far_disjoint
#print axioms BGT.Gap.Power.Rotations.Sketch.triple_far_disjoint
#check BGT.Gap.Power.Rotations.Sketch.slot_triple_count
#print axioms BGT.Gap.Power.Rotations.Sketch.slot_triple_count
#check BGT.Gap.Power.Rotations.Sketch.triple_meets_count
#print axioms BGT.Gap.Power.Rotations.Sketch.triple_meets_count
#check BGT.Gap.Power.Rotations.Sketch.purity_three_total
#print axioms BGT.Gap.Power.Rotations.Sketch.purity_three_total
#check BGT.Gap.Power.Rotations.Sketch.purity_three_estimate
#print axioms BGT.Gap.Power.Rotations.Sketch.purity_three_estimate
#check BGT.Gap.Power.Rotations.Sketch.four_tail_total
#print axioms BGT.Gap.Power.Rotations.Sketch.four_tail_total
#check BGT.Gap.Power.Rotations.Sketch.four_order_sum
#print axioms BGT.Gap.Power.Rotations.Sketch.four_order_sum
#check BGT.Gap.Power.Rotations.Sketch.quartic_variance
#print axioms BGT.Gap.Power.Rotations.Sketch.quartic_variance
#check BGT.Gap.Power.Rotations.Sketch.quartic_lists
#print axioms BGT.Gap.Power.Rotations.Sketch.quartic_lists
#check BGT.Gap.Power.Rotations.Sketch.quartic_scale
#print axioms BGT.Gap.Power.Rotations.Sketch.quartic_scale
#check BGT.Gap.Power.Rotations.Sketch.quartic_inflate
#print axioms BGT.Gap.Power.Rotations.Sketch.quartic_inflate
#check BGT.Gap.Power.Rotations.Sketch.both_pure
#print axioms BGT.Gap.Power.Rotations.Sketch.both_pure
#check BGT.Gap.Power.Rotations.Sketch.both_mul
#print axioms BGT.Gap.Power.Rotations.Sketch.both_mul
#check BGT.Gap.Power.Rotations.Sketch.both_ad
#print axioms BGT.Gap.Power.Rotations.Sketch.both_ad
#check BGT.Gap.Power.Rotations.Sketch.both_trace
#print axioms BGT.Gap.Power.Rotations.Sketch.both_trace
#check BGT.Gap.Power.Rotations.Sketch.both_adj
#print axioms BGT.Gap.Power.Rotations.Sketch.both_adj
#check BGT.Gap.Power.Rotations.Sketch.edges_adj
#print axioms BGT.Gap.Power.Rotations.Sketch.edges_adj
#check BGT.Gap.Power.Rotations.Sketch.edges_sq
#print axioms BGT.Gap.Power.Rotations.Sketch.edges_sq
#check BGT.Gap.Power.Rotations.Sketch.contract_proj
#print axioms BGT.Gap.Power.Rotations.Sketch.contract_proj
#check BGT.Gap.Power.Rotations.Sketch.edge_contract
#print axioms BGT.Gap.Power.Rotations.Sketch.edge_contract
#check BGT.Gap.Power.Rotations.Sketch.corner_contract
#print axioms BGT.Gap.Power.Rotations.Sketch.corner_contract
#check BGT.Gap.Power.Rotations.Sketch.mat_corner
#print axioms BGT.Gap.Power.Rotations.Sketch.mat_corner
#check BGT.Gap.Power.Rotations.Sketch.proj_trace_size
#print axioms BGT.Gap.Power.Rotations.Sketch.proj_trace_size
#check BGT.Gap.Power.Rotations.Sketch.edge_pair
#print axioms BGT.Gap.Power.Rotations.Sketch.edge_pair
#check BGT.Gap.Power.Rotations.Sketch.edge_mirror
#print axioms BGT.Gap.Power.Rotations.Sketch.edge_mirror
#check BGT.Gap.Power.Rotations.Sketch.ShortTail.edge_column
#print axioms BGT.Gap.Power.Rotations.Sketch.ShortTail.edge_column
#check BGT.Gap.Power.Rotations.Sketch.ShortTail.edge_pairs
#print axioms BGT.Gap.Power.Rotations.Sketch.ShortTail.edge_pairs
#check BGT.Gap.Power.Rotations.Sketch.edge_sum
#print axioms BGT.Gap.Power.Rotations.Sketch.edge_sum
#check BGT.Gap.Power.Rotations.Sketch.ShortTail.edge_bound
#print axioms BGT.Gap.Power.Rotations.Sketch.ShortTail.edge_bound
#check BGT.Gap.Power.Rotations.Sketch.lineTest_rank
#print axioms BGT.Gap.Power.Rotations.Sketch.lineTest_rank
#check BGT.Gap.Power.Rotations.Sketch.lineTest_perp
#print axioms BGT.Gap.Power.Rotations.Sketch.lineTest_perp
#check BGT.Gap.Power.Rotations.Sketch.free_column
#print axioms BGT.Gap.Power.Rotations.Sketch.free_column
#check BGT.Gap.Power.Rotations.Sketch.free_operator
#print axioms BGT.Gap.Power.Rotations.Sketch.free_operator
#check BGT.Gap.Power.Rotations.Sketch.unscale_tensor
#print axioms BGT.Gap.Power.Rotations.Sketch.unscale_tensor
#check BGT.Gap.Power.Rotations.Sketch.corner_thin
#print axioms BGT.Gap.Power.Rotations.Sketch.corner_thin
#check BGT.Gap.Power.Rotations.Sketch.edge_defect
#print axioms BGT.Gap.Power.Rotations.Sketch.edge_defect
#check BGT.Gap.Power.Rotations.Sketch.edge_move
#print axioms BGT.Gap.Power.Rotations.Sketch.edge_move
#check BGT.Gap.Power.Rotations.Sketch.edge_read
#print axioms BGT.Gap.Power.Rotations.Sketch.edge_read
#check BGT.Gap.Power.Rotations.Sketch.OnPairs.tensor_diff
#print axioms BGT.Gap.Power.Rotations.Sketch.OnPairs.tensor_diff
#check BGT.Gap.Power.Rotations.Sketch.line_read
#print axioms BGT.Gap.Power.Rotations.Sketch.line_read
#check BGT.Gap.Power.Rotations.Sketch.read_balance
#print axioms BGT.Gap.Power.Rotations.Sketch.read_balance
#check BGT.Gap.Power.Rotations.Sketch.joint_separation
#print axioms BGT.Gap.Power.Rotations.Sketch.joint_separation
#check BGT.Gap.Power.Rotations.Sketch.joint_card
#print axioms BGT.Gap.Power.Rotations.Sketch.joint_card
#check BGT.Gap.Power.Rotations.Sketch.overlap_scale
#print axioms BGT.Gap.Power.Rotations.Sketch.overlap_scale
#check BGT.Gap.Power.Rotations.Sketch.overlap_scale_small
#print axioms BGT.Gap.Power.Rotations.Sketch.overlap_scale_small
#check BGT.Gap.Power.Rotations.Sketch.scale_terms
#print axioms BGT.Gap.Power.Rotations.Sketch.scale_terms
#check BGT.Gap.Power.Rotations.Sketch.rank_allowance
#print axioms BGT.Gap.Power.Rotations.Sketch.rank_allowance
#check BGT.Gap.Power.Rotations.Sketch.room_for_loops
#print axioms BGT.Gap.Power.Rotations.Sketch.room_for_loops
#check BGT.Gap.Power.Rotations.Sketch.relaxed_errors
#print axioms BGT.Gap.Power.Rotations.Sketch.relaxed_errors
#check BGT.Gap.Power.Rotations.Sketch.paint_union
#print axioms BGT.Gap.Power.Rotations.Sketch.paint_union
#check BGT.Gap.Power.Rotations.Sketch.paint_as_prod
#print axioms BGT.Gap.Power.Rotations.Sketch.paint_as_prod
#check BGT.Gap.Power.Rotations.Sketch.paint_mean
#print axioms BGT.Gap.Power.Rotations.Sketch.paint_mean
#check BGT.Gap.Power.Rotations.Sketch.paint_bounds
#print axioms BGT.Gap.Power.Rotations.Sketch.paint_bounds
#check BGT.Gap.Power.Rotations.Sketch.paint_zero
#print axioms BGT.Gap.Power.Rotations.Sketch.paint_zero
#check BGT.Gap.Power.Rotations.Sketch.reverse_five
#print axioms BGT.Gap.Power.Rotations.Sketch.reverse_five
#check BGT.Gap.Power.Rotations.Sketch.color_disjoint
#print axioms BGT.Gap.Power.Rotations.Sketch.color_disjoint
#check BGT.Gap.Power.Rotations.Sketch.paint_product
#print axioms BGT.Gap.Power.Rotations.Sketch.paint_product
#check BGT.Gap.Power.Rotations.Sketch.cell_deviation
#print axioms BGT.Gap.Power.Rotations.Sketch.cell_deviation
#check BGT.Gap.Power.Rotations.Sketch.paint_variance
#print axioms BGT.Gap.Power.Rotations.Sketch.paint_variance
#check BGT.Gap.Power.Rotations.Sketch.five_cap
#print axioms BGT.Gap.Power.Rotations.Sketch.five_cap
#check BGT.Gap.Power.Rotations.Sketch.fifth_step
#print axioms BGT.Gap.Power.Rotations.Sketch.fifth_step
#check BGT.Gap.Power.Rotations.Sketch.fifth_product
#print axioms BGT.Gap.Power.Rotations.Sketch.fifth_product
#check BGT.Gap.Power.Rotations.Sketch.paint_good
#print axioms BGT.Gap.Power.Rotations.Sketch.paint_good
#check BGT.Gap.Power.Rotations.Sketch.paint_single
#print axioms BGT.Gap.Power.Rotations.Sketch.paint_single
#check BGT.Gap.Power.Rotations.Sketch.paint_pairs
#print axioms BGT.Gap.Power.Rotations.Sketch.paint_pairs
#check BGT.Gap.Power.Rotations.Sketch.paint_product_le
#print axioms BGT.Gap.Power.Rotations.Sketch.paint_product_le
#check BGT.Gap.Power.Rotations.Sketch.paint_sum
#print axioms BGT.Gap.Power.Rotations.Sketch.paint_sum
#check BGT.Gap.Power.Rotations.Sketch.fifth_room
#print axioms BGT.Gap.Power.Rotations.Sketch.fifth_room
#check BGT.Gap.Power.Rotations.Sketch.purity_one_fifth
#print axioms BGT.Gap.Power.Rotations.Sketch.purity_one_fifth
#check BGT.Gap.Power.Rotations.Sketch.purity_two_fifth
#print axioms BGT.Gap.Power.Rotations.Sketch.purity_two_fifth
#check BGT.Gap.Power.Rotations.Sketch.quadruple_meets_sym
#print axioms BGT.Gap.Power.Rotations.Sketch.quadruple_meets_sym
#check BGT.Gap.Power.Rotations.Sketch.quadruple_far_disjoint
#print axioms BGT.Gap.Power.Rotations.Sketch.quadruple_far_disjoint
#check BGT.Gap.Power.Rotations.Sketch.slot_quadruple_count
#print axioms BGT.Gap.Power.Rotations.Sketch.slot_quadruple_count
#check BGT.Gap.Power.Rotations.Sketch.quadruple_meets_count
#print axioms BGT.Gap.Power.Rotations.Sketch.quadruple_meets_count
#check BGT.Gap.Power.Rotations.Sketch.purity_four_total
#print axioms BGT.Gap.Power.Rotations.Sketch.purity_four_total
#check BGT.Gap.Power.Rotations.Sketch.purity_four_estimate
#print axioms BGT.Gap.Power.Rotations.Sketch.purity_four_estimate
#check BGT.Gap.Power.Rotations.Sketch.five_tail_total
#print axioms BGT.Gap.Power.Rotations.Sketch.five_tail_total
#check BGT.Gap.Power.Rotations.Sketch.five_order_sum
#print axioms BGT.Gap.Power.Rotations.Sketch.five_order_sum
#check BGT.Gap.Power.Rotations.Sketch.fifth_variance
#print axioms BGT.Gap.Power.Rotations.Sketch.fifth_variance
#check BGT.Gap.Power.Rotations.Sketch.fifth_lists
#print axioms BGT.Gap.Power.Rotations.Sketch.fifth_lists
#check BGT.Gap.Power.Rotations.Sketch.fifth_scale
#print axioms BGT.Gap.Power.Rotations.Sketch.fifth_scale
#check BGT.Gap.Power.Rotations.Sketch.fifth_identity
#print axioms BGT.Gap.Power.Rotations.Sketch.fifth_identity
#check BGT.Gap.Power.Rotations.Sketch.fifth_terms
#print axioms BGT.Gap.Power.Rotations.Sketch.fifth_terms
#check BGT.Gap.Power.Rotations.Sketch.double_meets_sym
#print axioms BGT.Gap.Power.Rotations.Sketch.double_meets_sym
#check BGT.Gap.Power.Rotations.Sketch.simple_meeting
#print axioms BGT.Gap.Power.Rotations.Sketch.simple_meeting
#check BGT.Gap.Power.Rotations.Sketch.double_meets_count
#print axioms BGT.Gap.Power.Rotations.Sketch.double_meets_count
#check BGT.Gap.Power.Rotations.Sketch.overlap_classes
#print axioms BGT.Gap.Power.Rotations.Sketch.overlap_classes
#check BGT.Gap.Power.Rotations.Sketch.class_bound
#print axioms BGT.Gap.Power.Rotations.Sketch.class_bound
#check BGT.Gap.Power.Rotations.Sketch.purity_three_sharp
#print axioms BGT.Gap.Power.Rotations.Sketch.purity_three_sharp
#check BGT.Gap.Power.Rotations.Sketch.triple_square
#print axioms BGT.Gap.Power.Rotations.Sketch.triple_square
#check BGT.Gap.Power.Rotations.Sketch.triple_adjusted
#print axioms BGT.Gap.Power.Rotations.Sketch.triple_adjusted
#check BGT.Gap.Power.Rotations.Sketch.triple_lists
#print axioms BGT.Gap.Power.Rotations.Sketch.triple_lists
#check BGT.Gap.Power.Rotations.Sketch.triple_terms
#print axioms BGT.Gap.Power.Rotations.Sketch.triple_terms
#check BGT.Gap.Power.Rotations.Sketch.trace_unit_adjoint
#print axioms BGT.Gap.Power.Rotations.Sketch.trace_unit_adjoint
#check BGT.Gap.Power.Rotations.Sketch.trace_unit_direct
#print axioms BGT.Gap.Power.Rotations.Sketch.trace_unit_direct
#check BGT.Gap.Power.Rotations.Sketch.trace_cross_vector
#print axioms BGT.Gap.Power.Rotations.Sketch.trace_cross_vector
#check BGT.Gap.Power.Rotations.Sketch.trace_cross_thin
#print axioms BGT.Gap.Power.Rotations.Sketch.trace_cross_thin
#check BGT.Gap.Power.Rotations.Sketch.Joined.weaken
#print axioms BGT.Gap.Power.Rotations.Sketch.Joined.weaken
#check BGT.Gap.Power.Rotations.Sketch.joined_const
#print axioms BGT.Gap.Power.Rotations.Sketch.joined_const
#check BGT.Gap.Power.Rotations.Sketch.Joined.mul
#print axioms BGT.Gap.Power.Rotations.Sketch.Joined.mul
#check BGT.Gap.Power.Rotations.Sketch.Joined.sub
#print axioms BGT.Gap.Power.Rotations.Sketch.Joined.sub
#check BGT.Gap.Power.Rotations.Sketch.joined_sum
#print axioms BGT.Gap.Power.Rotations.Sketch.joined_sum
#check BGT.Gap.Power.Rotations.Sketch.joined_trace
#print axioms BGT.Gap.Power.Rotations.Sketch.joined_trace
#check BGT.Gap.Power.Rotations.Sketch.joined_power_right
#print axioms BGT.Gap.Power.Rotations.Sketch.joined_power_right
#check BGT.Gap.Power.Rotations.Sketch.joined_power_left
#print axioms BGT.Gap.Power.Rotations.Sketch.joined_power_left
#check BGT.Gap.Power.Rotations.Sketch.joined_loop_term
#print axioms BGT.Gap.Power.Rotations.Sketch.joined_loop_term
#check BGT.Gap.Power.Rotations.Sketch.joined_loop_weight
#print axioms BGT.Gap.Power.Rotations.Sketch.joined_loop_weight
#check BGT.Gap.Power.Rotations.Sketch.tilted_trace_thin
#print axioms BGT.Gap.Power.Rotations.Sketch.tilted_trace_thin
#check BGT.Gap.Power.Rotations.Sketch.joined_double
#print axioms BGT.Gap.Power.Rotations.Sketch.joined_double
#check BGT.Gap.Power.Rotations.Sketch.joined_collected
#print axioms BGT.Gap.Power.Rotations.Sketch.joined_collected
#check BGT.Gap.Power.Rotations.Sketch.joined_loop_square
#print axioms BGT.Gap.Power.Rotations.Sketch.joined_loop_square
#check BGT.Gap.Power.Rotations.Sketch.joined_expectation
#print axioms BGT.Gap.Power.Rotations.Sketch.joined_expectation
#check BGT.Gap.Power.Rotations.Sketch.joined_scaled
#print axioms BGT.Gap.Power.Rotations.Sketch.joined_scaled
#check BGT.Gap.Power.Rotations.Sketch.separate_lists
#print axioms BGT.Gap.Power.Rotations.Sketch.separate_lists
#check BGT.Gap.Power.Rotations.Sketch.expand_weight
#print axioms BGT.Gap.Power.Rotations.Sketch.expand_weight
#check BGT.Gap.Power.Rotations.Sketch.flipped_test
#print axioms BGT.Gap.Power.Rotations.Sketch.flipped_test
#check BGT.Gap.Power.Rotations.Sketch.flipped_weight
#print axioms BGT.Gap.Power.Rotations.Sketch.flipped_weight
#check BGT.Gap.Power.Rotations.Sketch.flipped_symmetric
#print axioms BGT.Gap.Power.Rotations.Sketch.flipped_symmetric
#check BGT.Gap.Power.Rotations.Sketch.end_weight
#print axioms BGT.Gap.Power.Rotations.Sketch.end_weight
#check BGT.Gap.Power.Rotations.Sketch.flipped_sandwich
#print axioms BGT.Gap.Power.Rotations.Sketch.flipped_sandwich
#check BGT.Gap.Power.Rotations.Sketch.Reverses.weighted
#print axioms BGT.Gap.Power.Rotations.Sketch.Reverses.weighted
#check BGT.Gap.Power.Rotations.Sketch.five_weighted
#print axioms BGT.Gap.Power.Rotations.Sketch.five_weighted
#check BGT.Gap.Power.Rotations.Sketch.five_single
#print axioms BGT.Gap.Power.Rotations.Sketch.five_single
#check BGT.Gap.Power.Rotations.Sketch.exchange_pair
#print axioms BGT.Gap.Power.Rotations.Sketch.exchange_pair
#check BGT.Gap.Power.Rotations.Sketch.pair_frame
#print axioms BGT.Gap.Power.Rotations.Sketch.pair_frame
#check BGT.Gap.Power.Rotations.Sketch.PosFamily.sum_energy
#print axioms BGT.Gap.Power.Rotations.Sketch.PosFamily.sum_energy
#check BGT.Gap.Power.Rotations.Sketch.pairRows_inner
#print axioms BGT.Gap.Power.Rotations.Sketch.pairRows_inner
#check BGT.Gap.Power.Rotations.Sketch.pairRows_action
#print axioms BGT.Gap.Power.Rotations.Sketch.pairRows_action
#check BGT.Gap.Power.Rotations.Sketch.common_bound
#print axioms BGT.Gap.Power.Rotations.Sketch.common_bound
#check BGT.Gap.Power.Rotations.Sketch.incident_eq
#print axioms BGT.Gap.Power.Rotations.Sketch.incident_eq
#check BGT.Gap.Power.Rotations.Sketch.incident_sum
#print axioms BGT.Gap.Power.Rotations.Sketch.incident_sum
#check BGT.Gap.Power.Rotations.Sketch.incident_square
#print axioms BGT.Gap.Power.Rotations.Sketch.incident_square
#check BGT.Gap.Power.Rotations.Sketch.incident_cov
#print axioms BGT.Gap.Power.Rotations.Sketch.incident_cov
#check BGT.Gap.Power.Rotations.Sketch.pair_covariance
#print axioms BGT.Gap.Power.Rotations.Sketch.pair_covariance
#check BGT.Gap.Power.Rotations.Sketch.incident_variance
#print axioms BGT.Gap.Power.Rotations.Sketch.incident_variance
#check BGT.Gap.Power.Rotations.Sketch.purity_two_incident
#print axioms BGT.Gap.Power.Rotations.Sketch.purity_two_incident
#check BGT.Gap.Power.Rotations.Sketch.incident_lists
#print axioms BGT.Gap.Power.Rotations.Sketch.incident_lists
#check BGT.Gap.Power.Rotations.Sketch.incident_terms
#print axioms BGT.Gap.Power.Rotations.Sketch.incident_terms
#check BGT.Gap.Power.Rotations.Sketch.incident_scale
#print axioms BGT.Gap.Power.Rotations.Sketch.incident_scale
#check BGT.Gap.Power.Rotations.Sketch.exchange_twice
#print axioms BGT.Gap.Power.Rotations.Sketch.exchange_twice
#check BGT.Gap.Power.Rotations.Sketch.exchange_sum
#print axioms BGT.Gap.Power.Rotations.Sketch.exchange_sum
#check BGT.Gap.Power.Rotations.Sketch.exchange_combined
#print axioms BGT.Gap.Power.Rotations.Sketch.exchange_combined
#check BGT.Gap.Power.Rotations.Sketch.slots_apply
#print axioms BGT.Gap.Power.Rotations.Sketch.slots_apply
#check BGT.Gap.Power.Rotations.Sketch.slots_mul
#print axioms BGT.Gap.Power.Rotations.Sketch.slots_mul
#check BGT.Gap.Power.Rotations.Sketch.dual_slots
#print axioms BGT.Gap.Power.Rotations.Sketch.dual_slots
#check BGT.Gap.Power.Rotations.Sketch.dual_mul
#print axioms BGT.Gap.Power.Rotations.Sketch.dual_mul
#check BGT.Gap.Power.Rotations.Sketch.SuffixBound.one
#print axioms BGT.Gap.Power.Rotations.Sketch.SuffixBound.one
#check BGT.Gap.Power.Rotations.Sketch.dual_marginal
#print axioms BGT.Gap.Power.Rotations.Sketch.dual_marginal
#check BGT.Gap.Power.Rotations.Sketch.SuffixBound.step
#print axioms BGT.Gap.Power.Rotations.Sketch.SuffixBound.step
#check BGT.Gap.Power.Rotations.Sketch.SuffixBound.add
#print axioms BGT.Gap.Power.Rotations.Sketch.SuffixBound.add
#check BGT.Gap.Power.Rotations.Sketch.SuffixBound.last
#print axioms BGT.Gap.Power.Rotations.Sketch.SuffixBound.last
#check BGT.Gap.Power.Rotations.Sketch.class_away
#print axioms BGT.Gap.Power.Rotations.Sketch.class_away
#check BGT.Gap.Power.Rotations.Sketch.suffix_disjoint
#print axioms BGT.Gap.Power.Rotations.Sketch.suffix_disjoint
#check BGT.Gap.Power.Rotations.Sketch.disjoint_product
#print axioms BGT.Gap.Power.Rotations.Sketch.disjoint_product
#check BGT.Gap.Power.Rotations.Sketch.seven_union
#print axioms BGT.Gap.Power.Rotations.Sketch.seven_union
#check BGT.Gap.Power.Rotations.Sketch.seven_as_prod
#print axioms BGT.Gap.Power.Rotations.Sketch.seven_as_prod
#check BGT.Gap.Power.Rotations.Sketch.seven_mean
#print axioms BGT.Gap.Power.Rotations.Sketch.seven_mean
#check BGT.Gap.Power.Rotations.Sketch.seven_product
#print axioms BGT.Gap.Power.Rotations.Sketch.seven_product
#check BGT.Gap.Power.Rotations.Sketch.seven_cross
#print axioms BGT.Gap.Power.Rotations.Sketch.seven_cross
#check BGT.Gap.Power.Rotations.Sketch.sector_mean
#print axioms BGT.Gap.Power.Rotations.Sketch.sector_mean
#check BGT.Gap.Power.Rotations.Sketch.sector_balance
#print axioms BGT.Gap.Power.Rotations.Sketch.sector_balance
#check BGT.Gap.Power.Rotations.Sketch.product_close
#print axioms BGT.Gap.Power.Rotations.Sketch.product_close
#check BGT.Gap.Power.Rotations.Sketch.seven_operator
#print axioms BGT.Gap.Power.Rotations.Sketch.seven_operator
#check BGT.Gap.Power.Rotations.Sketch.sector_disjoint
#print axioms BGT.Gap.Power.Rotations.Sketch.sector_disjoint
#check BGT.Gap.Power.Rotations.Sketch.seven_room
#print axioms BGT.Gap.Power.Rotations.Sketch.seven_room
#check BGT.Gap.Power.Rotations.Sketch.purity_seven
#print axioms BGT.Gap.Power.Rotations.Sketch.purity_seven
#check BGT.Gap.Power.Rotations.Sketch.degree_meets_sym
#print axioms BGT.Gap.Power.Rotations.Sketch.degree_meets_sym
#check BGT.Gap.Power.Rotations.Sketch.degree_far_disjoint
#print axioms BGT.Gap.Power.Rotations.Sketch.degree_far_disjoint
#check BGT.Gap.Power.Rotations.Sketch.slot_degree_count
#print axioms BGT.Gap.Power.Rotations.Sketch.slot_degree_count
#check BGT.Gap.Power.Rotations.Sketch.degree_meets_count
#print axioms BGT.Gap.Power.Rotations.Sketch.degree_meets_count
#check BGT.Gap.Power.Rotations.Sketch.degree_purity
#print axioms BGT.Gap.Power.Rotations.Sketch.degree_purity
#check BGT.Gap.Power.Rotations.Sketch.six_tail_total
#print axioms BGT.Gap.Power.Rotations.Sketch.six_tail_total
#check BGT.Gap.Power.Rotations.Sketch.six_order_sum
#print axioms BGT.Gap.Power.Rotations.Sketch.six_order_sum
#check BGT.Gap.Power.Rotations.Sketch.sixth_variance
#print axioms BGT.Gap.Power.Rotations.Sketch.sixth_variance
#check BGT.Gap.Power.Rotations.Sketch.sixth_lists
#print axioms BGT.Gap.Power.Rotations.Sketch.sixth_lists
#check BGT.Gap.Power.Rotations.Sketch.sixth_terms
#print axioms BGT.Gap.Power.Rotations.Sketch.sixth_terms
#check BGT.Gap.Power.Rotations.Sketch.seventh_scale
#print axioms BGT.Gap.Power.Rotations.Sketch.seventh_scale
#check BGT.Gap.Power.Rotations.Sketch.power_gain_two
#print axioms BGT.Gap.Power.Rotations.Sketch.power_gain_two
#check BGT.Gap.Power.Rotations.Sketch.sparse_step
#print axioms BGT.Gap.Power.Rotations.Sketch.sparse_step
#check BGT.Gap.Power.Rotations.Sketch.sparse_product
#print axioms BGT.Gap.Power.Rotations.Sketch.sparse_product
#check BGT.Gap.Power.Rotations.Sketch.sparse_good
#print axioms BGT.Gap.Power.Rotations.Sketch.sparse_good
#check BGT.Gap.Power.Rotations.Sketch.sparse_sum
#print axioms BGT.Gap.Power.Rotations.Sketch.sparse_sum
#check BGT.Gap.Power.Rotations.Sketch.common_two_sym
#print axioms BGT.Gap.Power.Rotations.Sketch.common_two_sym
#check BGT.Gap.Power.Rotations.Sketch.common_one
#print axioms BGT.Gap.Power.Rotations.Sketch.common_one
#check BGT.Gap.Power.Rotations.Sketch.common_two_count
#print axioms BGT.Gap.Power.Rotations.Sketch.common_two_count
#check BGT.Gap.Power.Rotations.Sketch.sparse_cov
#print axioms BGT.Gap.Power.Rotations.Sketch.sparse_cov
#check BGT.Gap.Power.Rotations.Sketch.sparse_purity
#print axioms BGT.Gap.Power.Rotations.Sketch.sparse_purity
#check BGT.Gap.Power.Rotations.Sketch.seven_tail_total
#print axioms BGT.Gap.Power.Rotations.Sketch.seven_tail_total
#check BGT.Gap.Power.Rotations.Sketch.seven_order_sum
#print axioms BGT.Gap.Power.Rotations.Sketch.seven_order_sum
#check BGT.Gap.Power.Rotations.Sketch.seventh_variance
#print axioms BGT.Gap.Power.Rotations.Sketch.seventh_variance
#check BGT.Gap.Power.Rotations.Sketch.scale_tail
#print axioms BGT.Gap.Power.Rotations.Sketch.scale_tail
#check BGT.Gap.Power.Rotations.Sketch.sparse_estimates
#print axioms BGT.Gap.Power.Rotations.Sketch.sparse_estimates
#check BGT.Gap.Power.Rotations.Sketch.seventh_lists
#print axioms BGT.Gap.Power.Rotations.Sketch.seventh_lists
#check BGT.Gap.Power.Rotations.Sketch.seventh_terms
#print axioms BGT.Gap.Power.Rotations.Sketch.seventh_terms
#check BGT.Gap.Power.Rotations.Sketch.row_projected_trace
#print axioms BGT.Gap.Power.Rotations.Sketch.row_projected_trace
#check BGT.Gap.Power.Rotations.Sketch.row_trace
#print axioms BGT.Gap.Power.Rotations.Sketch.row_trace
#check BGT.Gap.Power.Rotations.Sketch.HasList.bound
#print axioms BGT.Gap.Power.Rotations.Sketch.HasList.bound
#check BGT.Gap.Power.Rotations.Sketch.HasList.mul
#print axioms BGT.Gap.Power.Rotations.Sketch.HasList.mul
#check BGT.Gap.Power.Rotations.Sketch.HasList.pow
#print axioms BGT.Gap.Power.Rotations.Sketch.HasList.pow
#check BGT.Gap.Power.Rotations.Sketch.list_of_finrank
#print axioms BGT.Gap.Power.Rotations.Sketch.list_of_finrank
#check BGT.Gap.Power.Rotations.Sketch.row_code
#print axioms BGT.Gap.Power.Rotations.Sketch.row_code
#check BGT.Gap.Power.Rotations.Sketch.sym_row
#print axioms BGT.Gap.Power.Rotations.Sketch.sym_row
#check BGT.Gap.Power.Rotations.Sketch.polynomial_code
#print axioms BGT.Gap.Power.Rotations.Sketch.polynomial_code
#check BGT.Gap.Power.Rotations.Sketch.specOp_apply
#print axioms BGT.Gap.Power.Rotations.Sketch.specOp_apply
#check BGT.Gap.Power.Rotations.Sketch.specOp_ext
#print axioms BGT.Gap.Power.Rotations.Sketch.specOp_ext
#check BGT.Gap.Power.Rotations.Sketch.specOp_mul
#print axioms BGT.Gap.Power.Rotations.Sketch.specOp_mul
#check BGT.Gap.Power.Rotations.Sketch.specOp_one
#print axioms BGT.Gap.Power.Rotations.Sketch.specOp_one
#check BGT.Gap.Power.Rotations.Sketch.liftRows_mono
#print axioms BGT.Gap.Power.Rotations.Sketch.liftRows_mono
#check BGT.Gap.Power.Rotations.Sketch.liftRows_one
#print axioms BGT.Gap.Power.Rotations.Sketch.liftRows_one
#check BGT.Gap.Power.Rotations.Sketch.liftRows_scalar
#print axioms BGT.Gap.Power.Rotations.Sketch.liftRows_scalar
#check BGT.Gap.Power.Rotations.Sketch.liftRows_mul
#print axioms BGT.Gap.Power.Rotations.Sketch.liftRows_mul
#check BGT.Gap.Power.Rotations.Sketch.liftRows_pow
#print axioms BGT.Gap.Power.Rotations.Sketch.liftRows_pow
#check BGT.Gap.Power.Rotations.Sketch.row_prod
#print axioms BGT.Gap.Power.Rotations.Sketch.row_prod
#check BGT.Gap.Power.Rotations.Sketch.row_det
#print axioms BGT.Gap.Power.Rotations.Sketch.row_det
#check BGT.Gap.Power.Rotations.Sketch.eval_det
#print axioms BGT.Gap.Power.Rotations.Sketch.eval_det
#check BGT.Gap.Power.Rotations.Sketch.specMatrix_toMatrix
#print axioms BGT.Gap.Power.Rotations.Sketch.specMatrix_toMatrix
#check BGT.Gap.Power.Rotations.Sketch.specMatrix_diagonal
#print axioms BGT.Gap.Power.Rotations.Sketch.specMatrix_diagonal
#check BGT.Gap.Power.Rotations.Sketch.specMatrix_det
#print axioms BGT.Gap.Power.Rotations.Sketch.specMatrix_det
#check BGT.Gap.Power.Rotations.Sketch.specMatrix_minor
#print axioms BGT.Gap.Power.Rotations.Sketch.specMatrix_minor
#check BGT.Gap.Power.Rotations.Sketch.elem_degree
#print axioms BGT.Gap.Power.Rotations.Sketch.elem_degree
#check BGT.Gap.Power.Rotations.Sketch.double_det_degree
#print axioms BGT.Gap.Power.Rotations.Sketch.double_det_degree
#check BGT.Gap.Power.Rotations.Sketch.turnSlope_eq
#print axioms BGT.Gap.Power.Rotations.Sketch.turnSlope_eq
#check BGT.Gap.Power.Rotations.Sketch.turnCos_one
#print axioms BGT.Gap.Power.Rotations.Sketch.turnCos_one
#check BGT.Gap.Power.Rotations.Sketch.turnSlope_one
#print axioms BGT.Gap.Power.Rotations.Sketch.turnSlope_one
#check BGT.Gap.Power.Rotations.Sketch.turnCos_energy
#print axioms BGT.Gap.Power.Rotations.Sketch.turnCos_energy
#check BGT.Gap.Power.Rotations.Sketch.turnCos_le
#print axioms BGT.Gap.Power.Rotations.Sketch.turnCos_le
#check BGT.Gap.Power.Rotations.Sketch.slope_step
#print axioms BGT.Gap.Power.Rotations.Sketch.slope_step
#check BGT.Gap.Power.Rotations.Sketch.turnSlope_energy
#print axioms BGT.Gap.Power.Rotations.Sketch.turnSlope_energy
#check BGT.Gap.Power.Rotations.Sketch.turnSlope_le
#print axioms BGT.Gap.Power.Rotations.Sketch.turnSlope_le
#check BGT.Gap.Power.Rotations.Sketch.row_power_mono
#print axioms BGT.Gap.Power.Rotations.Sketch.row_power_mono
#check BGT.Gap.Power.Rotations.Sketch.liftRows_mult
#print axioms BGT.Gap.Power.Rotations.Sketch.liftRows_mult
#check BGT.Gap.Power.Rotations.Sketch.liftRows_step
#print axioms BGT.Gap.Power.Rotations.Sketch.liftRows_step
#check BGT.Gap.Power.Rotations.Sketch.turnCos_degree
#print axioms BGT.Gap.Power.Rotations.Sketch.turnCos_degree
#check BGT.Gap.Power.Rotations.Sketch.slope_entry_rec
#print axioms BGT.Gap.Power.Rotations.Sketch.slope_entry_rec
#check BGT.Gap.Power.Rotations.Sketch.turnSlope_degree
#print axioms BGT.Gap.Power.Rotations.Sketch.turnSlope_degree
#check BGT.Gap.Power.Rotations.Sketch.peak_degree
#print axioms BGT.Gap.Power.Rotations.Sketch.peak_degree
#check BGT.Gap.Power.Rotations.Sketch.filter_degree
#print axioms BGT.Gap.Power.Rotations.Sketch.filter_degree
#check BGT.Gap.Power.Rotations.Sketch.peak_le
#print axioms BGT.Gap.Power.Rotations.Sketch.peak_le
#check BGT.Gap.Power.Rotations.Sketch.peak_one
#print axioms BGT.Gap.Power.Rotations.Sketch.peak_one
#check BGT.Gap.Power.Rotations.Sketch.filter_one
#print axioms BGT.Gap.Power.Rotations.Sketch.filter_one
#check BGT.Gap.Power.Rotations.Sketch.peak_product
#print axioms BGT.Gap.Power.Rotations.Sketch.peak_product
#check BGT.Gap.Power.Rotations.Sketch.elem_mean_bound
#print axioms BGT.Gap.Power.Rotations.Sketch.elem_mean_bound
#check BGT.Gap.Power.Rotations.Sketch.filter_decay
#print axioms BGT.Gap.Power.Rotations.Sketch.filter_decay
#check BGT.Gap.Power.Rotations.Sketch.filter_unit
#print axioms BGT.Gap.Power.Rotations.Sketch.filter_unit
#check BGT.Gap.Power.Rotations.Sketch.peak_far
#print axioms BGT.Gap.Power.Rotations.Sketch.peak_far
#check BGT.Gap.Power.Rotations.Sketch.pk_row_small
#print axioms BGT.Gap.Power.Rotations.Sketch.pk_row_small
#check BGT.Gap.Power.Rotations.Sketch.filter_kill
#print axioms BGT.Gap.Power.Rotations.Sketch.filter_kill
#check BGT.Gap.Power.Rotations.Sketch.cosOp_symm
#print axioms BGT.Gap.Power.Rotations.Sketch.cosOp_symm
#check BGT.Gap.Power.Rotations.Sketch.cosOp_contract
#print axioms BGT.Gap.Power.Rotations.Sketch.cosOp_contract
#check BGT.Gap.Power.Rotations.Sketch.cosOp_one
#print axioms BGT.Gap.Power.Rotations.Sketch.cosOp_one
#check BGT.Gap.Power.Rotations.Sketch.cosOp_trace
#print axioms BGT.Gap.Power.Rotations.Sketch.cosOp_trace
#check BGT.Gap.Power.Rotations.Sketch.cosOp_rec
#print axioms BGT.Gap.Power.Rotations.Sketch.cosOp_rec
#check BGT.Gap.Power.Rotations.Sketch.cosOp_eval
#print axioms BGT.Gap.Power.Rotations.Sketch.cosOp_eval
#check BGT.Gap.Power.Rotations.Sketch.cosOp_unit
#print axioms BGT.Gap.Power.Rotations.Sketch.cosOp_unit
#check BGT.Gap.Power.Rotations.Sketch.coordinate_space
#print axioms BGT.Gap.Power.Rotations.Sketch.coordinate_space
#check BGT.Gap.Power.Rotations.Sketch.cosine_lift
#print axioms BGT.Gap.Power.Rotations.Sketch.cosine_lift
#check BGT.Gap.Power.Rotations.Sketch.angle_diag
#print axioms BGT.Gap.Power.Rotations.Sketch.angle_diag
#check BGT.Gap.Power.Rotations.Sketch.angleValues_unit
#print axioms BGT.Gap.Power.Rotations.Sketch.angleValues_unit
#check BGT.Gap.Power.Rotations.Sketch.angleValues_one
#print axioms BGT.Gap.Power.Rotations.Sketch.angleValues_one
#check BGT.Gap.Power.Rotations.Sketch.angleFilter_unit
#print axioms BGT.Gap.Power.Rotations.Sketch.angleFilter_unit
#check BGT.Gap.Power.Rotations.Sketch.angleFilter_one
#print axioms BGT.Gap.Power.Rotations.Sketch.angleFilter_one
#check BGT.Gap.Power.Rotations.Sketch.angleFilter_degree
#print axioms BGT.Gap.Power.Rotations.Sketch.angleFilter_degree
#check BGT.Gap.Power.Rotations.Sketch.sieve_one
#print axioms BGT.Gap.Power.Rotations.Sketch.sieve_one
#check BGT.Gap.Power.Rotations.Sketch.sieve_unit
#print axioms BGT.Gap.Power.Rotations.Sketch.sieve_unit
#check BGT.Gap.Power.Rotations.Sketch.sieve_le
#print axioms BGT.Gap.Power.Rotations.Sketch.sieve_le
#check BGT.Gap.Power.Rotations.Sketch.sieve_degree
#print axioms BGT.Gap.Power.Rotations.Sketch.sieve_degree
#check BGT.Gap.Power.Rotations.Sketch.filter_code_b
#print axioms BGT.Gap.Power.Rotations.Sketch.filter_code_b
#check BGT.Gap.Power.Rotations.Sketch.filter_code
#print axioms BGT.Gap.Power.Rotations.Sketch.filter_code
#check BGT.Gap.Power.Rotations.Sketch.sparse_distance
#print axioms BGT.Gap.Power.Rotations.Sketch.sparse_distance
#check BGT.Gap.Power.Rotations.Sketch.many_distances
#print axioms BGT.Gap.Power.Rotations.Sketch.many_distances
#check BGT.Gap.Power.Rotations.Sketch.diagonal_realTr
#print axioms BGT.Gap.Power.Rotations.Sketch.diagonal_realTr
#check BGT.Gap.Power.Rotations.Sketch.mixed_diagonal
#print axioms BGT.Gap.Power.Rotations.Sketch.mixed_diagonal
#check BGT.Gap.Power.Rotations.Sketch.ctau_mul_cos
#print axioms BGT.Gap.Power.Rotations.Sketch.ctau_mul_cos
#check BGT.Gap.Power.Rotations.Sketch.cosine_square_mean
#print axioms BGT.Gap.Power.Rotations.Sketch.cosine_square_mean
#check BGT.Gap.Power.Rotations.Sketch.mixed_peak
#print axioms BGT.Gap.Power.Rotations.Sketch.mixed_peak
#check BGT.Gap.Power.Rotations.Sketch.cosine_mixed_lower
#print axioms BGT.Gap.Power.Rotations.Sketch.cosine_mixed_lower
#check BGT.Gap.Power.Rotations.Sketch.cosine_second
#print axioms BGT.Gap.Power.Rotations.Sketch.cosine_second
#check BGT.Gap.Power.Rotations.Sketch.angles_apart
#print axioms BGT.Gap.Power.Rotations.Sketch.angles_apart
#check BGT.Gap.Power.Rotations.Sketch.unitPhase_norm
#print axioms BGT.Gap.Power.Rotations.Sketch.unitPhase_norm
#check BGT.Gap.Power.Rotations.Sketch.unitPhase_nz
#print axioms BGT.Gap.Power.Rotations.Sketch.unitPhase_nz
#check BGT.Gap.Power.Rotations.Sketch.unitPhase_zero
#print axioms BGT.Gap.Power.Rotations.Sketch.unitPhase_zero
#check BGT.Gap.Power.Rotations.Sketch.unitPhase_add
#print axioms BGT.Gap.Power.Rotations.Sketch.unitPhase_add
#check BGT.Gap.Power.Rotations.Sketch.unitPhase_sub
#print axioms BGT.Gap.Power.Rotations.Sketch.unitPhase_sub
#check BGT.Gap.Power.Rotations.Sketch.unitPhase_nat
#print axioms BGT.Gap.Power.Rotations.Sketch.unitPhase_nat
#check BGT.Gap.Power.Rotations.Sketch.unitPhase_arg
#print axioms BGT.Gap.Power.Rotations.Sketch.unitPhase_arg
#check BGT.Gap.Power.Rotations.Sketch.unitPhase_of_unit
#print axioms BGT.Gap.Power.Rotations.Sketch.unitPhase_of_unit
#check BGT.Gap.Power.Rotations.Sketch.unitPhase_arc
#print axioms BGT.Gap.Power.Rotations.Sketch.unitPhase_arc
#check BGT.Gap.Power.Rotations.Sketch.unitPhase_lip
#print axioms BGT.Gap.Power.Rotations.Sketch.unitPhase_lip
#check BGT.Gap.Power.Rotations.Sketch.unitPhase_error
#print axioms BGT.Gap.Power.Rotations.Sketch.unitPhase_error
#check BGT.Gap.Power.Rotations.Sketch.PhasePath.nz
#print axioms BGT.Gap.Power.Rotations.Sketch.PhasePath.nz
#check BGT.Gap.Power.Rotations.Sketch.PhasePath.error
#print axioms BGT.Gap.Power.Rotations.Sketch.PhasePath.error
#check BGT.Gap.Power.Rotations.Sketch.PhasePath.lift
#print axioms BGT.Gap.Power.Rotations.Sketch.PhasePath.lift
#check BGT.Gap.Power.Rotations.Sketch.PhasePath.approx_add
#print axioms BGT.Gap.Power.Rotations.Sketch.PhasePath.approx_add
#check BGT.Gap.Power.Rotations.Sketch.almost_linear
#print axioms BGT.Gap.Power.Rotations.Sketch.almost_linear
#check BGT.Gap.Power.Rotations.Sketch.PhasePath.approx
#print axioms BGT.Gap.Power.Rotations.Sketch.PhasePath.approx
#check BGT.Gap.Power.Rotations.Sketch.real_unit_cases
#print axioms BGT.Gap.Power.Rotations.Sketch.real_unit_cases
#check BGT.Gap.Power.Rotations.Sketch.real_unit_rigid
#print axioms BGT.Gap.Power.Rotations.Sketch.real_unit_rigid
#check BGT.Gap.Power.Rotations.Sketch.PhasePath.real
#print axioms BGT.Gap.Power.Rotations.Sketch.PhasePath.real
#check BGT.Gap.Power.Rotations.Sketch.unitPhase_real
#print axioms BGT.Gap.Power.Rotations.Sketch.unitPhase_real
#check BGT.Gap.Power.Rotations.Sketch.power_phase_error
#print axioms BGT.Gap.Power.Rotations.Sketch.power_phase_error
#check BGT.Gap.Power.Rotations.Sketch.power_phase_real
#print axioms BGT.Gap.Power.Rotations.Sketch.power_phase_real
#check BGT.Gap.Power.Rotations.Sketch.power_phase_path
#print axioms BGT.Gap.Power.Rotations.Sketch.power_phase_path
#check BGT.Gap.Power.Rotations.Sketch.power_phase_approx
#print axioms BGT.Gap.Power.Rotations.Sketch.power_phase_approx
#check BGT.Gap.Power.Rotations.Sketch.scale_product
#print axioms BGT.Gap.Power.Rotations.Sketch.scale_product
#check BGT.Gap.Power.Rotations.Sketch.scale_nat
#print axioms BGT.Gap.Power.Rotations.Sketch.scale_nat
#check BGT.Gap.Power.Rotations.Sketch.scale_unit
#print axioms BGT.Gap.Power.Rotations.Sketch.scale_unit
#check BGT.Gap.Power.Rotations.Sketch.scale_central
#print axioms BGT.Gap.Power.Rotations.Sketch.scale_central
#check BGT.Gap.Power.Rotations.Sketch.scale_symmetric
#print axioms BGT.Gap.Power.Rotations.Sketch.scale_symmetric
#check BGT.Gap.Power.Rotations.Sketch.twist_error
#print axioms BGT.Gap.Power.Rotations.Sketch.twist_error
#check BGT.Gap.Power.Rotations.Sketch.frame_sum_bound
#print axioms BGT.Gap.Power.Rotations.Sketch.frame_sum_bound
#check BGT.Gap.Power.Rotations.Sketch.twist_close
#print axioms BGT.Gap.Power.Rotations.Sketch.twist_close
#check BGT.Gap.Power.Rotations.Sketch.frame_gram
#print axioms BGT.Gap.Power.Rotations.Sketch.frame_gram
#check BGT.Gap.Power.Rotations.Sketch.unitary_power
#print axioms BGT.Gap.Power.Rotations.Sketch.unitary_power
#check BGT.Gap.Power.Rotations.Sketch.twist_frame
#print axioms BGT.Gap.Power.Rotations.Sketch.twist_frame
#check BGT.Gap.Power.Rotations.Sketch.frame_scalar_approx
#print axioms BGT.Gap.Power.Rotations.Sketch.frame_scalar_approx
#check BGT.Gap.Power.Rotations.Sketch.twist_residual
#print axioms BGT.Gap.Power.Rotations.Sketch.twist_residual
#check BGT.Gap.Power.Rotations.Sketch.inverse_residual
#print axioms BGT.Gap.Power.Rotations.Sketch.inverse_residual
#check BGT.Gap.Power.Rotations.Sketch.cosine_residual
#print axioms BGT.Gap.Power.Rotations.Sketch.cosine_residual
#check BGT.Gap.Power.Rotations.Sketch.FlatMean.gram
#print axioms BGT.Gap.Power.Rotations.Sketch.FlatMean.gram
#check BGT.Gap.Power.Rotations.Sketch.flat_mean
#print axioms BGT.Gap.Power.Rotations.Sketch.flat_mean
#check BGT.Gap.Power.Rotations.Sketch.frame_basis
#print axioms BGT.Gap.Power.Rotations.Sketch.frame_basis
#check BGT.Gap.Power.Rotations.Sketch.badVectors_count
#print axioms BGT.Gap.Power.Rotations.Sketch.badVectors_count
#check BGT.Gap.Power.Rotations.Sketch.flat_bad
#print axioms BGT.Gap.Power.Rotations.Sketch.flat_bad
#check BGT.Gap.Power.Rotations.Sketch.good_axis
#print axioms BGT.Gap.Power.Rotations.Sketch.good_axis
#check BGT.Gap.Power.Rotations.Sketch.eigen_cluster
#print axioms BGT.Gap.Power.Rotations.Sketch.eigen_cluster
#check BGT.Gap.Power.Rotations.Sketch.cosine_cluster
#print axioms BGT.Gap.Power.Rotations.Sketch.cosine_cluster
#check BGT.Gap.Power.Rotations.Sketch.gram_cluster
#print axioms BGT.Gap.Power.Rotations.Sketch.gram_cluster
#check BGT.Gap.Power.Rotations.Sketch.resonance_kill
#print axioms BGT.Gap.Power.Rotations.Sketch.resonance_kill
#check BGT.Gap.Power.Rotations.Sketch.flat_singular
#print axioms BGT.Gap.Power.Rotations.Sketch.flat_singular
#check BGT.Gap.Power.Rotations.Sketch.flat_factors
#print axioms BGT.Gap.Power.Rotations.Sketch.flat_factors
#check BGT.Gap.Power.Rotations.Sketch.Early.subset
#print axioms BGT.Gap.Power.Rotations.Sketch.Early.subset
#check BGT.Gap.Power.Rotations.Sketch.Early.low
#print axioms BGT.Gap.Power.Rotations.Sketch.Early.low
#check BGT.Gap.Power.Rotations.Sketch.Early.square
#print axioms BGT.Gap.Power.Rotations.Sketch.Early.square
#check BGT.Gap.Power.Rotations.Sketch.bias_step
#print axioms BGT.Gap.Power.Rotations.Sketch.bias_step
#check BGT.Gap.Power.Rotations.Sketch.Early.flat
#print axioms BGT.Gap.Power.Rotations.Sketch.Early.flat
#check BGT.Gap.Power.Rotations.Sketch.fine_rectangles
#print axioms BGT.Gap.Power.Rotations.Sketch.fine_rectangles
#check BGT.Gap.Power.Rotations.Sketch.fine_products
#print axioms BGT.Gap.Power.Rotations.Sketch.fine_products
#check BGT.Gap.Power.Rotations.Sketch.fine_scalars
#print axioms BGT.Gap.Power.Rotations.Sketch.fine_scalars
#check BGT.Gap.Power.Rotations.Sketch.flat_cover
#print axioms BGT.Gap.Power.Rotations.Sketch.flat_cover
#check BGT.Gap.Power.Rotations.Sketch.EarlyOrbit.initial
#print axioms BGT.Gap.Power.Rotations.Sketch.EarlyOrbit.initial
#check BGT.Gap.Power.Rotations.Sketch.EarlyOrbit.mem
#print axioms BGT.Gap.Power.Rotations.Sketch.EarlyOrbit.mem
#check BGT.Gap.Power.Rotations.Sketch.EarlyOrbit.lift
#print axioms BGT.Gap.Power.Rotations.Sketch.EarlyOrbit.lift
#check BGT.Gap.Power.Rotations.Sketch.bias_reverse
#print axioms BGT.Gap.Power.Rotations.Sketch.bias_reverse
#check BGT.Gap.Power.Rotations.Sketch.Early.small
#print axioms BGT.Gap.Power.Rotations.Sketch.Early.small
#check BGT.Gap.Power.Rotations.Sketch.EarlyOrbit.kill
#print axioms BGT.Gap.Power.Rotations.Sketch.EarlyOrbit.kill
#check BGT.Gap.Power.Rotations.Sketch.EarlyFamily.cluster
#print axioms BGT.Gap.Power.Rotations.Sketch.EarlyFamily.cluster
#check BGT.Gap.Power.Rotations.Sketch.coordinate_price_bound
#print axioms BGT.Gap.Power.Rotations.Sketch.coordinate_price_bound
#check BGT.Gap.Power.Rotations.Sketch.sieve_price_bound
#print axioms BGT.Gap.Power.Rotations.Sketch.sieve_price_bound
#check BGT.Gap.Power.Rotations.Sketch.filter_discount
#print axioms BGT.Gap.Power.Rotations.Sketch.filter_discount
#check BGT.Gap.Power.Rotations.Sketch.filter_small
#print axioms BGT.Gap.Power.Rotations.Sketch.filter_small
#check BGT.Gap.Power.Rotations.Sketch.filter_price
#print axioms BGT.Gap.Power.Rotations.Sketch.filter_price
#check BGT.Gap.Power.Rotations.Sketch.filter_card
#print axioms BGT.Gap.Power.Rotations.Sketch.filter_card
#check BGT.Gap.Power.Rotations.Sketch.arcLength_pos
#print axioms BGT.Gap.Power.Rotations.Sketch.arcLength_pos
#check BGT.Gap.Power.Rotations.Sketch.arcLength_cast
#print axioms BGT.Gap.Power.Rotations.Sketch.arcLength_cast
#check BGT.Gap.Power.Rotations.Sketch.arcThreshold_pos
#print axioms BGT.Gap.Power.Rotations.Sketch.arcThreshold_pos
#check BGT.Gap.Power.Rotations.Sketch.arcThreshold_small
#print axioms BGT.Gap.Power.Rotations.Sketch.arcThreshold_small
#check BGT.Gap.Power.Rotations.Sketch.two_openingLength
#print axioms BGT.Gap.Power.Rotations.Sketch.two_openingLength
#check BGT.Gap.Power.Rotations.Sketch.openingLength_pos
#print axioms BGT.Gap.Power.Rotations.Sketch.openingLength_pos
#check BGT.Gap.Power.Rotations.Sketch.openingPowers_two
#print axioms BGT.Gap.Power.Rotations.Sketch.openingPowers_two
#check BGT.Gap.Power.Rotations.Sketch.ArcScale.large
#print axioms BGT.Gap.Power.Rotations.Sketch.ArcScale.large
#check BGT.Gap.Power.Rotations.Sketch.SafePair.first
#print axioms BGT.Gap.Power.Rotations.Sketch.SafePair.first
#check BGT.Gap.Power.Rotations.Sketch.SafePair.start_or_high
#print axioms BGT.Gap.Power.Rotations.Sketch.SafePair.start_or_high
#check BGT.Gap.Power.Rotations.Sketch.SafeFamily.opening
#print axioms BGT.Gap.Power.Rotations.Sketch.SafeFamily.opening
#check BGT.Gap.Power.Rotations.Sketch.contraction_lower
#print axioms BGT.Gap.Power.Rotations.Sketch.contraction_lower
#check BGT.Gap.Power.Rotations.Sketch.contraction_equiv
#print axioms BGT.Gap.Power.Rotations.Sketch.contraction_equiv
#check BGT.Gap.Power.Rotations.Sketch.fixed_space
#print axioms BGT.Gap.Power.Rotations.Sketch.fixed_space
#check BGT.Gap.Power.Rotations.Sketch.unit_in_space
#print axioms BGT.Gap.Power.Rotations.Sketch.unit_in_space
#check BGT.Gap.Power.Rotations.Sketch.inner_nearby
#print axioms BGT.Gap.Power.Rotations.Sketch.inner_nearby
#check BGT.Gap.Power.Rotations.Sketch.fixed_images
#print axioms BGT.Gap.Power.Rotations.Sketch.fixed_images
#check BGT.Gap.Power.Rotations.Sketch.opening_wide
#print axioms BGT.Gap.Power.Rotations.Sketch.opening_wide
#check BGT.Gap.Power.Rotations.Sketch.Ready.opening_safe
#print axioms BGT.Gap.Power.Rotations.Sketch.Ready.opening_safe
#check BGT.Gap.Power.Rotations.Sketch.Ready.safe_relatives
#print axioms BGT.Gap.Power.Rotations.Sketch.Ready.safe_relatives
#check BGT.Gap.Power.Rotations.Sketch.Ready.safe_orbit
#print axioms BGT.Gap.Power.Rotations.Sketch.Ready.safe_orbit
#check BGT.Gap.Power.Rotations.Sketch.opening_width
#print axioms BGT.Gap.Power.Rotations.Sketch.opening_width
#check BGT.Gap.Power.Rotations.Sketch.Ready.opening_word
#print axioms BGT.Gap.Power.Rotations.Sketch.Ready.opening_word
#check BGT.Gap.Power.Rotations.Sketch.opening_budget
#print axioms BGT.Gap.Power.Rotations.Sketch.opening_budget
#check BGT.Gap.Power.Rotations.Sketch.opening_fee
#print axioms BGT.Gap.Power.Rotations.Sketch.opening_fee
#check BGT.Gap.Power.Rotations.Sketch.opening_wide_twelve
#print axioms BGT.Gap.Power.Rotations.Sketch.opening_wide_twelve
#check BGT.Gap.Power.Rotations.Sketch.opening_conflict
#print axioms BGT.Gap.Power.Rotations.Sketch.opening_conflict
#check BGT.Gap.Power.Rotations.Sketch.Design.precise
#print axioms BGT.Gap.Power.Rotations.Sketch.Design.precise
#check BGT.Gap.Power.Rotations.Sketch.Design.adaptive_square
#print axioms BGT.Gap.Power.Rotations.Sketch.Design.adaptive_square
#check BGT.Gap.Power.Rotations.Sketch.enough_arc
#print axioms BGT.Gap.Power.Rotations.Sketch.enough_arc
#check BGT.Gap.Power.Rotations.Sketch.arc_steps_length
#print axioms BGT.Gap.Power.Rotations.Sketch.arc_steps_length
#check BGT.Gap.Power.Rotations.Sketch.initial_deficit
#print axioms BGT.Gap.Power.Rotations.Sketch.initial_deficit
#check BGT.Gap.Power.Rotations.Sketch.adaptive_gain
#print axioms BGT.Gap.Power.Rotations.Sketch.adaptive_gain
#check BGT.Gap.Power.Rotations.Sketch.Design.adaptive_advance
#print axioms BGT.Gap.Power.Rotations.Sketch.Design.adaptive_advance
#check BGT.Gap.Power.Rotations.Sketch.Design.adaptive_stop
#print axioms BGT.Gap.Power.Rotations.Sketch.Design.adaptive_stop
#check BGT.Gap.Power.Rotations.Sketch.span_base
#print axioms BGT.Gap.Power.Rotations.Sketch.span_base
#check BGT.Gap.Power.Rotations.Sketch.opening_poly
#print axioms BGT.Gap.Power.Rotations.Sketch.opening_poly
#check BGT.Gap.Power.Rotations.Sketch.span_room
#print axioms BGT.Gap.Power.Rotations.Sketch.span_room
#check BGT.Gap.Power.Rotations.Sketch.Design.adaptive_word
#print axioms BGT.Gap.Power.Rotations.Sketch.Design.adaptive_word
#check BGT.Gap.Power.Rotations.Sketch.Design.after_opening
#print axioms BGT.Gap.Power.Rotations.Sketch.Design.after_opening
#check BGT.Gap.Power.Rotations.Sketch.opening_windows_fit
#print axioms BGT.Gap.Power.Rotations.Sketch.opening_windows_fit
#check BGT.Gap.Power.Rotations.Sketch.Sampling.million_shift
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.million_shift
#check BGT.Gap.Power.Rotations.Sketch.Sampling.scale_move
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.scale_move
#check BGT.Gap.Power.Rotations.Sketch.Sampling.wide_shell
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.wide_shell
#check BGT.Gap.Power.Rotations.Sketch.Sampling.block_short
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.block_short
#check BGT.Gap.Power.Rotations.Sketch.Sampling.block_length
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.block_length
#check BGT.Gap.Power.Rotations.Sketch.Sampling.relatives_block
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.relatives_block
#check BGT.Gap.Power.Rotations.Sketch.Sampling.regular_shell
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.regular_shell
#check BGT.Gap.Power.Rotations.Sketch.arcThreshold_few_at
#print axioms BGT.Gap.Power.Rotations.Sketch.arcThreshold_few_at
#check BGT.Gap.Power.Rotations.Sketch.resonance_exponent_at
#print axioms BGT.Gap.Power.Rotations.Sketch.resonance_exponent_at
#check BGT.Gap.Power.Rotations.Sketch.resonance_decay_at
#print axioms BGT.Gap.Power.Rotations.Sketch.resonance_decay_at
#check BGT.Gap.Power.Rotations.Sketch.gap_room
#print axioms BGT.Gap.Power.Rotations.Sketch.gap_room
#check BGT.Gap.Power.Rotations.Sketch.gap_tiny
#print axioms BGT.Gap.Power.Rotations.Sketch.gap_tiny
#check BGT.Gap.Power.Rotations.Sketch.gap_initial_width
#print axioms BGT.Gap.Power.Rotations.Sketch.gap_initial_width
#check BGT.Gap.Power.Rotations.Sketch.SafeFamily.gap_rank
#print axioms BGT.Gap.Power.Rotations.Sketch.SafeFamily.gap_rank
#check BGT.Gap.Power.Rotations.Sketch.orbit_projected_rank
#print axioms BGT.Gap.Power.Rotations.Sketch.orbit_projected_rank
#check BGT.Gap.Power.Rotations.Sketch.SafeFamily.projected
#print axioms BGT.Gap.Power.Rotations.Sketch.SafeFamily.projected
#check BGT.Gap.Power.Rotations.Sketch.gap_wide
#print axioms BGT.Gap.Power.Rotations.Sketch.gap_wide
#check BGT.Gap.Power.Rotations.Sketch.Ready.gap_safe
#print axioms BGT.Gap.Power.Rotations.Sketch.Ready.gap_safe
#check BGT.Gap.Power.Rotations.Sketch.Ready.gap_relatives
#print axioms BGT.Gap.Power.Rotations.Sketch.Ready.gap_relatives
#check BGT.Gap.Power.Rotations.Sketch.Ready.gap_orbit
#print axioms BGT.Gap.Power.Rotations.Sketch.Ready.gap_orbit
#check BGT.Gap.Power.Rotations.Sketch.gap_wide_twelve
#print axioms BGT.Gap.Power.Rotations.Sketch.gap_wide_twelve
#check BGT.Gap.Power.Rotations.Sketch.gap_base
#print axioms BGT.Gap.Power.Rotations.Sketch.gap_base
#check BGT.Gap.Power.Rotations.Sketch.Ready.gap_rank
#print axioms BGT.Gap.Power.Rotations.Sketch.Ready.gap_rank
#check BGT.Gap.Power.Rotations.Sketch.gap_index_fits
#print axioms BGT.Gap.Power.Rotations.Sketch.gap_index_fits
#check BGT.Gap.Power.Rotations.Sketch.gap_cost
#print axioms BGT.Gap.Power.Rotations.Sketch.gap_cost
#check BGT.Gap.Power.Rotations.Sketch.gap_conflict
#print axioms BGT.Gap.Power.Rotations.Sketch.gap_conflict
#check BGT.Gap.Power.Rotations.Sketch.gap_poly
#print axioms BGT.Gap.Power.Rotations.Sketch.gap_poly
#check BGT.Gap.Power.Rotations.Sketch.gap_length
#print axioms BGT.Gap.Power.Rotations.Sketch.gap_length
#check BGT.Gap.Power.Rotations.Sketch.Design.gap_word
#print axioms BGT.Gap.Power.Rotations.Sketch.Design.gap_word
#check BGT.Gap.Power.Rotations.Sketch.Ready.gap_initial
#print axioms BGT.Gap.Power.Rotations.Sketch.Ready.gap_initial
#check BGT.Gap.Power.Rotations.Sketch.Design.gap_step
#print axioms BGT.Gap.Power.Rotations.Sketch.Design.gap_step
#check BGT.Gap.Power.Rotations.Sketch.score_precision_at
#print axioms BGT.Gap.Power.Rotations.Sketch.score_precision_at
#check BGT.Gap.Power.Rotations.Sketch.Design.ascend_at
#print axioms BGT.Gap.Power.Rotations.Sketch.Design.ascend_at
#check BGT.Gap.Power.Rotations.Sketch.Design.accurate
#print axioms BGT.Gap.Power.Rotations.Sketch.Design.accurate
#check BGT.Gap.Power.Rotations.Sketch.score_path_at
#print axioms BGT.Gap.Power.Rotations.Sketch.score_path_at
#check BGT.Gap.Power.Rotations.Sketch.charge_budget
#print axioms BGT.Gap.Power.Rotations.Sketch.charge_budget
#check BGT.Gap.Power.Rotations.Sketch.terminal_ascent
#print axioms BGT.Gap.Power.Rotations.Sketch.terminal_ascent
#check BGT.Gap.Power.Rotations.Sketch.successive_ascents
#print axioms BGT.Gap.Power.Rotations.Sketch.successive_ascents
#check BGT.Gap.Power.Rotations.Sketch.two_ascents
#print axioms BGT.Gap.Power.Rotations.Sketch.two_ascents
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.simultaneous
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.simultaneous
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.universal
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.universal
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.circle_parts
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.circle_parts
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.common_arc
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.common_arc
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.sampled_order
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.sampled_order
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.get_centers
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.get_centers
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.kernel_small
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.kernel_small
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.interpolate
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.interpolate
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.interpolator_exists
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.interpolator_exists
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.weight_power
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.weight_power
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.detector_bound
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.detector_bound
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.detector_small
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.detector_small
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.trial_degree
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.trial_degree
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.symmetric_identity
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.symmetric_identity
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.PowerSums.symmetric
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.PowerSums.symmetric
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.detector_degree
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.detector_degree
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.common_axes
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.common_axes
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.imaginary_list
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.imaginary_list
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.real_list
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.real_list
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.phase_list
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.phase_list
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.relative_powers
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.relative_powers
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.first_order
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.first_order
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.Screen.matrix
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.Screen.matrix
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.Screen.rank
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.Screen.rank
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.bins_fit
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.bins_fit
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.degree_price
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.degree_price
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.screen_room
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.screen_room
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.build_screen
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.build_screen
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.Screen.card
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.Screen.card
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.divisor_factor
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.divisor_factor
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.divisor_power
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.divisor_power
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.divisor_price
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.divisor_price
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.gcd_charge
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.gcd_charge
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.gcd_total
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.gcd_total
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.weighted_total
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.weighted_total
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.clipped_dvd
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.clipped_dvd
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.clipped_orders
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.clipped_orders
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.local_maximum
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.local_maximum
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.choose_exponent
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.choose_exponent
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.score_room
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.score_room
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.stable_powers
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.stable_powers
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.balanced_trace
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.balanced_trace
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.ad_column
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.ad_column
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.ad_pairs
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.ad_pairs
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.ad_mass
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.ad_mass
#check BGT.Gap.Power.Rotations.Sketch.tested_fit
#print axioms BGT.Gap.Power.Rotations.Sketch.tested_fit
#check BGT.Gap.Power.Rotations.Sketch.high_difference
#print axioms BGT.Gap.Power.Rotations.Sketch.high_difference
#check BGT.Gap.Power.Rotations.Sketch.weighted_word
#print axioms BGT.Gap.Power.Rotations.Sketch.weighted_word
#check BGT.Gap.Power.Rotations.Sketch.Ready.balanced_start
#print axioms BGT.Gap.Power.Rotations.Sketch.Ready.balanced_start
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.root_factors
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.root_factors
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.root_band
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.root_band
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.below_256
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.below_256
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.large_product
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.large_product
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.root_price
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.root_price
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.root_multiples
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.root_multiples
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.root_gcd
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.root_gcd
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.root_charge
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.root_charge
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.bounded_orders
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.bounded_orders
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.root_average
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.root_average
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.clip_le
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.clip_le
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.clip_start
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.clip_start
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.clip_floor
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.clip_floor
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.root_tail
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.root_tail
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.fourth_trace
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.fourth_trace
#check BGT.Gap.Power.Rotations.Sketch.tested_fit
#print axioms BGT.Gap.Power.Rotations.Sketch.tested_fit
#check BGT.Gap.Power.Rotations.Sketch.weighted_word
#print axioms BGT.Gap.Power.Rotations.Sketch.weighted_word
#check BGT.Gap.Power.Rotations.Sketch.Ready.balanced_start
#print axioms BGT.Gap.Power.Rotations.Sketch.Ready.balanced_start
#check BGT.Gap.Power.Rotations.Sketch.opening_budget
#print axioms BGT.Gap.Power.Rotations.Sketch.opening_budget
#check BGT.Gap.Power.Rotations.Sketch.two_ascents
#print axioms BGT.Gap.Power.Rotations.Sketch.two_ascents
#check BGT.Gap.Power.Rotations.Sketch.divisorBase_eq
#print axioms BGT.Gap.Power.Rotations.Sketch.divisorBase_eq
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.divisor_degree
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.divisor_degree
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.divisor_limit
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.divisor_limit
#check BGT.Gap.Power.Rotations.Sketch.twin_mass
#print axioms BGT.Gap.Power.Rotations.Sketch.twin_mass
#check BGT.Gap.Power.Rotations.Sketch.twin_outer
#print axioms BGT.Gap.Power.Rotations.Sketch.twin_outer
#check BGT.Gap.Power.Rotations.Sketch.twin_inner
#print axioms BGT.Gap.Power.Rotations.Sketch.twin_inner
#check BGT.Gap.Power.Rotations.Sketch.twin_inserts
#print axioms BGT.Gap.Power.Rotations.Sketch.twin_inserts
#check BGT.Gap.Power.Rotations.Sketch.twin_distance
#print axioms BGT.Gap.Power.Rotations.Sketch.twin_distance
#check BGT.Gap.Power.Rotations.Sketch.twin_slices
#print axioms BGT.Gap.Power.Rotations.Sketch.twin_slices
#check BGT.Gap.Power.Rotations.Sketch.twin_equivariant
#print axioms BGT.Gap.Power.Rotations.Sketch.twin_equivariant
#check BGT.Gap.Power.Rotations.Sketch.twin_motion
#print axioms BGT.Gap.Power.Rotations.Sketch.twin_motion
#check BGT.Gap.Power.Rotations.Sketch.twin_peel
#print axioms BGT.Gap.Power.Rotations.Sketch.twin_peel
#check BGT.Gap.Power.Rotations.Sketch.twin_scale
#print axioms BGT.Gap.Power.Rotations.Sketch.twin_scale
#check BGT.Gap.Power.Rotations.Sketch.twin_purity
#print axioms BGT.Gap.Power.Rotations.Sketch.twin_purity
#check BGT.Gap.Power.Rotations.Sketch.twin_variance
#print axioms BGT.Gap.Power.Rotations.Sketch.twin_variance
#check BGT.Gap.Power.Rotations.Sketch.twin_cost
#print axioms BGT.Gap.Power.Rotations.Sketch.twin_cost
#check BGT.Gap.Power.Rotations.Sketch.twin_lists
#print axioms BGT.Gap.Power.Rotations.Sketch.twin_lists
#check BGT.Gap.Power.Rotations.Sketch.moment_order_le
#print axioms BGT.Gap.Power.Rotations.Sketch.moment_order_le
#check BGT.Gap.Power.Rotations.Sketch.wide_fee
#print axioms BGT.Gap.Power.Rotations.Sketch.wide_fee
#check BGT.Gap.Power.Rotations.Sketch.weighted_word
#print axioms BGT.Gap.Power.Rotations.Sketch.weighted_word
#check BGT.Gap.Power.Rotations.Sketch.Ready.balanced_start
#print axioms BGT.Gap.Power.Rotations.Sketch.Ready.balanced_start
#check BGT.Gap.Power.Rotations.Sketch.opening_budget
#print axioms BGT.Gap.Power.Rotations.Sketch.opening_budget
#check BGT.Gap.Power.Rotations.Sketch.two_ascents
#print axioms BGT.Gap.Power.Rotations.Sketch.two_ascents
#check BGT.Gap.Power.Rotations.Sketch.projected_band
#print axioms BGT.Gap.Power.Rotations.Sketch.projected_band
#check BGT.Gap.Power.Rotations.Sketch.opening_angle_bound
#print axioms BGT.Gap.Power.Rotations.Sketch.opening_angle_bound
#check BGT.Gap.Power.Rotations.Sketch.SafeFamily.opening
#print axioms BGT.Gap.Power.Rotations.Sketch.SafeFamily.opening
#check BGT.Gap.Power.Rotations.Sketch.weighted_word
#print axioms BGT.Gap.Power.Rotations.Sketch.weighted_word
#check BGT.Gap.Power.Rotations.Sketch.Ready.balanced_start
#print axioms BGT.Gap.Power.Rotations.Sketch.Ready.balanced_start
#check BGT.Gap.Power.Rotations.Sketch.two_ascents
#print axioms BGT.Gap.Power.Rotations.Sketch.two_ascents
#check BGT.Gap.Power.Rotations.packing_mono
#print axioms BGT.Gap.Power.Rotations.packing_mono
#check BGT.Gap.Power.Rotations.price_power
#print axioms BGT.Gap.Power.Rotations.price_power
#check BGT.Gap.Power.Rotations.round_up
#print axioms BGT.Gap.Power.Rotations.round_up
#check BGT.Gap.Power.Rotations.finer
#print axioms BGT.Gap.Power.Rotations.finer
#check BGT.Gap.Power.Rotations.huge_ratio
#print axioms BGT.Gap.Power.Rotations.huge_ratio
#check BGT.Gap.Power.Rotations.large_space
#print axioms BGT.Gap.Power.Rotations.large_space
#check BGT.Gap.Power.Rotations.massive
#print axioms BGT.Gap.Power.Rotations.massive
#check BGT.Gap.Power.Rotations.power_room
#print axioms BGT.Gap.Power.Rotations.power_room
#check BGT.Gap.Power.Rotations.select_weak
#print axioms BGT.Gap.Power.Rotations.select_weak
#check BGT.Gap.Power.Rotations.NoSplitAfter.block
#print axioms BGT.Gap.Power.Rotations.NoSplitAfter.block
#check BGT.Gap.Power.Rotations.Weak.stable
#print axioms BGT.Gap.Power.Rotations.Weak.stable
#check BGT.Gap.Power.Rotations.strong_dim
#print axioms BGT.Gap.Power.Rotations.strong_dim
#check BGT.Gap.Power.Rotations.tower_big
#print axioms BGT.Gap.Power.Rotations.tower_big
#check BGT.Gap.Power.Rotations.tower_one
#print axioms BGT.Gap.Power.Rotations.tower_one
#check BGT.Gap.Power.Rotations.tower_pos
#print axioms BGT.Gap.Power.Rotations.tower_pos
#check BGT.Gap.Power.Rotations.tower_raise
#print axioms BGT.Gap.Power.Rotations.tower_raise
#check BGT.Gap.Power.Rotations.Ready.cells
#print axioms BGT.Gap.Power.Rotations.Ready.cells
#check BGT.Gap.Power.Rotations.ScalarBlock.cells
#print axioms BGT.Gap.Power.Rotations.ScalarBlock.cells
#check BGT.Gap.Power.Rotations.ScalarCells.uniform
#print axioms BGT.Gap.Power.Rotations.ScalarCells.uniform
#check BGT.Gap.Power.Rotations.from_ready
#print axioms BGT.Gap.Power.Rotations.from_ready
#check BGT.Gap.Power.Rotations.no_ready
#print axioms BGT.Gap.Power.Rotations.no_ready
#check BGT.Gap.Power.Rotations.record_cost
#print axioms BGT.Gap.Power.Rotations.record_cost
#check BGT.Gap.Power.Rotations.record_fits
#print axioms BGT.Gap.Power.Rotations.record_fits
#check BGT.Gap.Power.Rotations.scale_floor
#print axioms BGT.Gap.Power.Rotations.scale_floor
#check BGT.Gap.Power.Rotations.mat_frame
#print axioms BGT.Gap.Power.Rotations.mat_frame
#check BGT.Gap.Power.Rotations.mat_vec
#print axioms BGT.Gap.Power.Rotations.mat_vec
#check BGT.Gap.Power.Rotations.pair_inner
#print axioms BGT.Gap.Power.Rotations.pair_inner
#check BGT.Gap.Power.Rotations.pair_norm
#print axioms BGT.Gap.Power.Rotations.pair_norm
#check BGT.Gap.Power.Rotations.rebuild
#print axioms BGT.Gap.Power.Rotations.rebuild
#check BGT.Gap.Power.Rotations.vec_bound
#print axioms BGT.Gap.Power.Rotations.vec_bound
#check BGT.Gap.Power.Rotations.vec_mat
#print axioms BGT.Gap.Power.Rotations.vec_mat
#check BGT.Gap.Power.Rotations.vec_norm
#print axioms BGT.Gap.Power.Rotations.vec_norm
#check BGT.Gap.Power.Rotations.pair_rank
#print axioms BGT.Gap.Power.Rotations.pair_rank
#check BGT.Gap.Power.Rotations.pair_stability
#print axioms BGT.Gap.Power.Rotations.pair_stability
#check BGT.Gap.Power.Rotations.pair_tail
#print axioms BGT.Gap.Power.Rotations.pair_tail
#check BGT.Gap.Power.Rotations.polynomial_le_tower
#print axioms BGT.Gap.Power.Rotations.polynomial_le_tower
#check BGT.Gap.Power.Rotations.threshold_pos
#print axioms BGT.Gap.Power.Rotations.threshold_pos
#check BGT.Gap.Power.Rotations.threshold_small
#print axioms BGT.Gap.Power.Rotations.threshold_small
#check BGT.Gap.Power.Rotations.marginal_comm
#print axioms BGT.Gap.Power.Rotations.marginal_comm
#check BGT.Gap.Power.Rotations.marginal_lip
#print axioms BGT.Gap.Power.Rotations.marginal_lip
#check BGT.Gap.Power.Rotations.mat_slice_le
#print axioms BGT.Gap.Power.Rotations.mat_slice_le
#check BGT.Gap.Power.Rotations.Sketch.slice_assoc
#print axioms BGT.Gap.Power.Rotations.Sketch.slice_assoc
#check BGT.Gap.Power.Rotations.Sketch.slice_cov
#print axioms BGT.Gap.Power.Rotations.Sketch.slice_cov
#check BGT.Gap.Power.Rotations.Sketch.slice_mass
#print axioms BGT.Gap.Power.Rotations.Sketch.slice_mass
#check BGT.Gap.Power.Rotations.Sketch.power_big
#print axioms BGT.Gap.Power.Rotations.Sketch.power_big
#check BGT.Gap.Power.Rotations.Sketch.power_gain
#print axioms BGT.Gap.Power.Rotations.Sketch.power_gain
#check BGT.Gap.Power.Rotations.Sketch.power_mono
#print axioms BGT.Gap.Power.Rotations.Sketch.power_mono
#check BGT.Gap.Power.Rotations.Sketch.power_mul
#print axioms BGT.Gap.Power.Rotations.Sketch.power_mul
#check BGT.Gap.Power.Rotations.Sketch.power_one
#print axioms BGT.Gap.Power.Rotations.Sketch.power_one
#check BGT.Gap.Power.Rotations.Sketch.power_pos
#print axioms BGT.Gap.Power.Rotations.Sketch.power_pos
#check BGT.Gap.Power.Rotations.Sketch.sample_fit
#print axioms BGT.Gap.Power.Rotations.Sketch.sample_fit
#check BGT.Gap.Power.Rotations.Sketch.moves.comm
#print axioms BGT.Gap.Power.Rotations.Sketch.moves.comm
#check BGT.Gap.Power.Rotations.Sketch.array_size
#print axioms BGT.Gap.Power.Rotations.Sketch.array_size
#check BGT.Gap.Power.Rotations.Sketch.probe_cost
#print axioms BGT.Gap.Power.Rotations.Sketch.probe_cost
#check BGT.Gap.Power.Rotations.Sketch.probe_cost_pair
#print axioms BGT.Gap.Power.Rotations.Sketch.probe_cost_pair
#check BGT.Gap.Power.Rotations.Sketch.sample_change_cost
#print axioms BGT.Gap.Power.Rotations.Sketch.sample_change_cost
#check BGT.Gap.Power.Rotations.Sketch.tower_mono
#print axioms BGT.Gap.Power.Rotations.Sketch.tower_mono
#check BGT.Gap.Power.Rotations.Sketch.freeze
#print axioms BGT.Gap.Power.Rotations.Sketch.freeze
#check BGT.Gap.Power.Rotations.Sketch.scale_close
#print axioms BGT.Gap.Power.Rotations.Sketch.scale_close
#check BGT.Gap.Power.Rotations.Sketch.combined_scale
#print axioms BGT.Gap.Power.Rotations.Sketch.combined_scale
#check BGT.Gap.Power.Rotations.Sketch.defect_fit
#print axioms BGT.Gap.Power.Rotations.Sketch.defect_fit
#check BGT.Gap.Power.Rotations.Sketch.sample_scale
#print axioms BGT.Gap.Power.Rotations.Sketch.sample_scale
#check BGT.Gap.Power.Rotations.Sketch.trace_cost
#print axioms BGT.Gap.Power.Rotations.Sketch.trace_cost
#check BGT.Gap.Power.Rotations.Sketch.recording_room
#print axioms BGT.Gap.Power.Rotations.Sketch.recording_room
#check BGT.Gap.Power.Rotations.Sketch.regroup_moves
#print axioms BGT.Gap.Power.Rotations.Sketch.regroup_moves
#check BGT.Gap.Power.Rotations.Sketch.capture_dim
#print axioms BGT.Gap.Power.Rotations.Sketch.capture_dim
#check BGT.Gap.Power.Rotations.Sketch.Captures.unit
#print axioms BGT.Gap.Power.Rotations.Sketch.Captures.unit
#check BGT.Gap.Power.Rotations.Sketch.Spread.projection
#print axioms BGT.Gap.Power.Rotations.Sketch.Spread.projection
#check BGT.Gap.Power.Rotations.Sketch.Spread.return_bound
#print axioms BGT.Gap.Power.Rotations.Sketch.Spread.return_bound
#check BGT.Gap.Power.Rotations.Sketch.projection_pair
#print axioms BGT.Gap.Power.Rotations.Sketch.projection_pair
#check BGT.Gap.Power.Rotations.Sketch.BlockStable.orth
#print axioms BGT.Gap.Power.Rotations.Sketch.BlockStable.orth
#check BGT.Gap.Power.Rotations.Sketch.BlockStable.project
#print axioms BGT.Gap.Power.Rotations.Sketch.BlockStable.project
#check BGT.Gap.Power.Rotations.Sketch.renorm_flat
#print axioms BGT.Gap.Power.Rotations.Sketch.renorm_flat
#check BGT.Gap.Power.Rotations.Sketch.first_scalar
#print axioms BGT.Gap.Power.Rotations.Sketch.first_scalar
#check BGT.Gap.Power.Rotations.Sketch.removal_rem
#print axioms BGT.Gap.Power.Rotations.Sketch.removal_rem
#check BGT.Gap.Power.Rotations.Sketch.removal_total
#print axioms BGT.Gap.Power.Rotations.Sketch.removal_total
#check BGT.Gap.Power.Rotations.Sketch.unit_count
#print axioms BGT.Gap.Power.Rotations.Sketch.unit_count
#check BGT.Gap.Power.Rotations.Sketch.unit_wide
#print axioms BGT.Gap.Power.Rotations.Sketch.unit_wide
#check BGT.Gap.Power.Rotations.Sketch.tensor_power
#print axioms BGT.Gap.Power.Rotations.Sketch.tensor_power
#check BGT.Gap.Power.Rotations.Sketch.tail_card
#print axioms BGT.Gap.Power.Rotations.Sketch.tail_card
#check BGT.Gap.Power.Rotations.Sketch.design_fee
#print axioms BGT.Gap.Power.Rotations.Sketch.design_fee
#check BGT.Gap.Power.Rotations.Sketch.design_move
#print axioms BGT.Gap.Power.Rotations.Sketch.design_move
#check BGT.Gap.Power.Rotations.Sketch.design_precision
#print axioms BGT.Gap.Power.Rotations.Sketch.design_precision
#check BGT.Gap.Power.Rotations.Sketch.design_small
#print axioms BGT.Gap.Power.Rotations.Sketch.design_small
#check BGT.Gap.Power.Rotations.Sketch.integral_step
#print axioms BGT.Gap.Power.Rotations.Sketch.integral_step
#check BGT.Gap.Power.Rotations.Sketch.track_box
#print axioms BGT.Gap.Power.Rotations.Sketch.track_box
#check BGT.Gap.Power.Rotations.Sketch.track_positive
#print axioms BGT.Gap.Power.Rotations.Sketch.track_positive
#check BGT.Gap.Power.Rotations.Sketch.testProd_displace
#print axioms BGT.Gap.Power.Rotations.Sketch.testProd_displace
#check BGT.Gap.Power.Rotations.Sketch.testProd_mean
#print axioms BGT.Gap.Power.Rotations.Sketch.testProd_mean
#check BGT.Gap.Power.Rotations.Sketch.Design.left
#print axioms BGT.Gap.Power.Rotations.Sketch.Design.left
#check BGT.Gap.Power.Rotations.Sketch.design_block
#print axioms BGT.Gap.Power.Rotations.Sketch.design_block
#check BGT.Gap.Power.Rotations.Sketch.word_central
#print axioms BGT.Gap.Power.Rotations.Sketch.word_central
#check BGT.Gap.Power.Rotations.Sketch.Jet.average
#print axioms BGT.Gap.Power.Rotations.Sketch.Jet.average
#check BGT.Gap.Power.Rotations.Sketch.expect_bound
#print axioms BGT.Gap.Power.Rotations.Sketch.expect_bound
#check BGT.Gap.Power.Rotations.Sketch.expect_eq
#print axioms BGT.Gap.Power.Rotations.Sketch.expect_eq
#check BGT.Gap.Power.Rotations.Sketch.mean_shift
#print axioms BGT.Gap.Power.Rotations.Sketch.mean_shift
#check BGT.Gap.Power.Rotations.Sketch.stride_budget
#print axioms BGT.Gap.Power.Rotations.Sketch.stride_budget
#check BGT.Gap.Power.Rotations.Sketch.stride_le
#print axioms BGT.Gap.Power.Rotations.Sketch.stride_le
#check BGT.Gap.Power.Rotations.Sketch.stride_pos
#print axioms BGT.Gap.Power.Rotations.Sketch.stride_pos
#check BGT.Gap.Power.Rotations.Sketch.MatrixWord.fixed
#print axioms BGT.Gap.Power.Rotations.Sketch.MatrixWord.fixed
#check BGT.Gap.Power.Rotations.Sketch.MatrixWord.fixed_mul
#print axioms BGT.Gap.Power.Rotations.Sketch.MatrixWord.fixed_mul
#check BGT.Gap.Power.Rotations.Sketch.MatrixWord.mul
#print axioms BGT.Gap.Power.Rotations.Sketch.MatrixWord.mul
#check BGT.Gap.Power.Rotations.Sketch.MatrixWord.tr
#print axioms BGT.Gap.Power.Rotations.Sketch.MatrixWord.tr
#check BGT.Gap.Power.Rotations.Sketch.MatrixWord.weaken
#print axioms BGT.Gap.Power.Rotations.Sketch.MatrixWord.weaken
#check BGT.Gap.Power.Rotations.Sketch.RealWord.mul
#print axioms BGT.Gap.Power.Rotations.Sketch.RealWord.mul
#check BGT.Gap.Power.Rotations.Sketch.RealWord.sub
#print axioms BGT.Gap.Power.Rotations.Sketch.RealWord.sub
#check BGT.Gap.Power.Rotations.Sketch.RealWord.weaken
#print axioms BGT.Gap.Power.Rotations.Sketch.RealWord.weaken
#check BGT.Gap.Power.Rotations.Sketch.four_cost
#print axioms BGT.Gap.Power.Rotations.Sketch.four_cost
#check BGT.Gap.Power.Rotations.Sketch.real_word_sum
#print axioms BGT.Gap.Power.Rotations.Sketch.real_word_sum
#check BGT.Gap.Power.Rotations.Sketch.wordBudget_mono
#print axioms BGT.Gap.Power.Rotations.Sketch.wordBudget_mono
#check BGT.Gap.Power.Rotations.Sketch.wordBudget_one
#print axioms BGT.Gap.Power.Rotations.Sketch.wordBudget_one
#check BGT.Gap.Power.Rotations.Sketch.wordBudget_pos
#print axioms BGT.Gap.Power.Rotations.Sketch.wordBudget_pos
#check BGT.Gap.Power.Rotations.Sketch.wordBudget_prod
#print axioms BGT.Gap.Power.Rotations.Sketch.wordBudget_prod
#check BGT.Gap.Power.Rotations.Sketch.Tangent.trace
#print axioms BGT.Gap.Power.Rotations.Sketch.Tangent.trace
#check BGT.Gap.Power.Rotations.Sketch.Tangent.weight
#print axioms BGT.Gap.Power.Rotations.Sketch.Tangent.weight
#check BGT.Gap.Power.Rotations.Sketch.Weight.weaken
#print axioms BGT.Gap.Power.Rotations.Sketch.Weight.weaken
#check BGT.Gap.Power.Rotations.Sketch.weight_const
#print axioms BGT.Gap.Power.Rotations.Sketch.weight_const
#check BGT.Gap.Power.Rotations.Sketch.Tangent.loop_term
#print axioms BGT.Gap.Power.Rotations.Sketch.Tangent.loop_term
#check BGT.Gap.Power.Rotations.Sketch.loopTerm_bound
#print axioms BGT.Gap.Power.Rotations.Sketch.loopTerm_bound
#check BGT.Gap.Power.Rotations.Sketch.trace_small
#print axioms BGT.Gap.Power.Rotations.Sketch.trace_small
#check BGT.Gap.Power.Rotations.Sketch.expect_double
#print axioms BGT.Gap.Power.Rotations.Sketch.expect_double
#check BGT.Gap.Power.Rotations.Sketch.expect_full
#print axioms BGT.Gap.Power.Rotations.Sketch.expect_full
#check BGT.Gap.Power.Rotations.Sketch.expect_le_abs
#print axioms BGT.Gap.Power.Rotations.Sketch.expect_le_abs
#check BGT.Gap.Power.Rotations.Sketch.expect_scale
#print axioms BGT.Gap.Power.Rotations.Sketch.expect_scale
#check BGT.Gap.Power.Rotations.Sketch.expect_sub
#print axioms BGT.Gap.Power.Rotations.Sketch.expect_sub
#check BGT.Gap.Power.Rotations.Sketch.expect_sum
#print axioms BGT.Gap.Power.Rotations.Sketch.expect_sum
#check BGT.Gap.Power.Rotations.Sketch.square_trick
#print axioms BGT.Gap.Power.Rotations.Sketch.square_trick
#check BGT.Gap.Power.Rotations.Sketch.stride_dimension
#print axioms BGT.Gap.Power.Rotations.Sketch.stride_dimension
#check BGT.Gap.Power.Rotations.Sketch.trace_budget
#print axioms BGT.Gap.Power.Rotations.Sketch.trace_budget
#check BGT.Gap.Power.Rotations.Sketch.first_cost
#print axioms BGT.Gap.Power.Rotations.Sketch.first_cost
#check BGT.Gap.Power.Rotations.Sketch.loop_unweighted
#print axioms BGT.Gap.Power.Rotations.Sketch.loop_unweighted
#check BGT.Gap.Power.Rotations.Sketch.loop_zero
#print axioms BGT.Gap.Power.Rotations.Sketch.loop_zero
#check BGT.Gap.Power.Rotations.Sketch.scalar_skew
#print axioms BGT.Gap.Power.Rotations.Sketch.scalar_skew
#check BGT.Gap.Power.Rotations.Sketch.spun_symm
#print axioms BGT.Gap.Power.Rotations.Sketch.spun_symm
#check BGT.Gap.Power.Rotations.Sketch.spun_tau
#print axioms BGT.Gap.Power.Rotations.Sketch.spun_tau
#check BGT.Gap.Power.Rotations.Sketch.tau_skew
#print axioms BGT.Gap.Power.Rotations.Sketch.tau_skew
#check BGT.Gap.Power.Rotations.Sketch.tau_skew_symm
#print axioms BGT.Gap.Power.Rotations.Sketch.tau_skew_symm
#check BGT.Gap.Power.Rotations.Sketch.unit_skew
#print axioms BGT.Gap.Power.Rotations.Sketch.unit_skew
#check BGT.Gap.Power.Rotations.Sketch.GoodTrace.partial
#print axioms BGT.Gap.Power.Rotations.Sketch.GoodTrace.partial
#check BGT.Gap.Power.Rotations.Sketch.good_of_square
#print axioms BGT.Gap.Power.Rotations.Sketch.good_of_square
#check BGT.Gap.Power.Rotations.Sketch.sum_abs_square
#print axioms BGT.Gap.Power.Rotations.Sketch.sum_abs_square
#check BGT.Gap.Power.Rotations.Sketch.Ready.has_one
#print axioms BGT.Gap.Power.Rotations.Sketch.Ready.has_one
#check BGT.Gap.Power.Rotations.Sketch.Ready.nontrivial
#print axioms BGT.Gap.Power.Rotations.Sketch.Ready.nontrivial
#check BGT.Gap.Power.Rotations.Sketch.sample_error
#print axioms BGT.Gap.Power.Rotations.Sketch.sample_error
#check BGT.Gap.Power.Rotations.Sketch.word_commutator
#print axioms BGT.Gap.Power.Rotations.Sketch.word_commutator
#check BGT.Gap.Power.Rotations.Sketch.word_inv
#print axioms BGT.Gap.Power.Rotations.Sketch.word_inv
#check BGT.Gap.Power.Rotations.Sketch.invPower_gain
#print axioms BGT.Gap.Power.Rotations.Sketch.invPower_gain
#check BGT.Gap.Power.Rotations.Sketch.invPower_mono
#print axioms BGT.Gap.Power.Rotations.Sketch.invPower_mono
#check BGT.Gap.Power.Rotations.Sketch.invPower_mul
#print axioms BGT.Gap.Power.Rotations.Sketch.invPower_mul
#check BGT.Gap.Power.Rotations.Sketch.invPower_pos
#print axioms BGT.Gap.Power.Rotations.Sketch.invPower_pos
#check BGT.Gap.Power.Rotations.Sketch.invPower_tiny
#print axioms BGT.Gap.Power.Rotations.Sketch.invPower_tiny
#check BGT.Gap.Power.Rotations.Sketch.keep_bias
#print axioms BGT.Gap.Power.Rotations.Sketch.keep_bias
#check BGT.Gap.Power.Rotations.Sketch.length_twice
#print axioms BGT.Gap.Power.Rotations.Sketch.length_twice
#check BGT.Gap.Power.Rotations.Sketch.angle_net
#print axioms BGT.Gap.Power.Rotations.Sketch.angle_net
#check BGT.Gap.Power.Rotations.Sketch.deviation_norm
#print axioms BGT.Gap.Power.Rotations.Sketch.deviation_norm
#check BGT.Gap.Power.Rotations.Sketch.deviation_trace
#print axioms BGT.Gap.Power.Rotations.Sketch.deviation_trace
#check BGT.Gap.Power.Rotations.Sketch.rank_room
#print axioms BGT.Gap.Power.Rotations.Sketch.rank_room
#check BGT.Gap.Power.Rotations.Sketch.scale_difference
#print axioms BGT.Gap.Power.Rotations.Sketch.scale_difference
#check BGT.Gap.Power.Rotations.Sketch.coordinate_price
#print axioms BGT.Gap.Power.Rotations.Sketch.coordinate_price
#check BGT.Gap.Power.Rotations.Sketch.deviations_close
#print axioms BGT.Gap.Power.Rotations.Sketch.deviations_close
#check BGT.Gap.Power.Rotations.Sketch.scalar_price_loss
#print axioms BGT.Gap.Power.Rotations.Sketch.scalar_price_loss
#check BGT.Gap.Power.Rotations.Sketch.ad_frame
#print axioms BGT.Gap.Power.Rotations.Sketch.ad_frame
#check BGT.Gap.Power.Rotations.Sketch.ad_pair
#print axioms BGT.Gap.Power.Rotations.Sketch.ad_pair
#check BGT.Gap.Power.Rotations.Sketch.ad_pair_symm
#print axioms BGT.Gap.Power.Rotations.Sketch.ad_pair_symm
#check BGT.Gap.Power.Rotations.Sketch.ad_vec
#print axioms BGT.Gap.Power.Rotations.Sketch.ad_vec
#check BGT.Gap.Power.Rotations.Sketch.ad_word
#print axioms BGT.Gap.Power.Rotations.Sketch.ad_word
#check BGT.Gap.Power.Rotations.Sketch.ad_size
#print axioms BGT.Gap.Power.Rotations.Sketch.ad_size
#check BGT.Gap.Power.Rotations.Sketch.orbit_floor
#print axioms BGT.Gap.Power.Rotations.Sketch.orbit_floor
#check BGT.Gap.Power.Rotations.Sketch.orbit_poly
#print axioms BGT.Gap.Power.Rotations.Sketch.orbit_poly
#check BGT.Gap.Power.Rotations.Sketch.orbit_succ
#print axioms BGT.Gap.Power.Rotations.Sketch.orbit_succ
#check BGT.Gap.Power.Rotations.Sketch.orbit_upper
#print axioms BGT.Gap.Power.Rotations.Sketch.orbit_upper
#check BGT.Gap.Power.Rotations.Sketch.dyadic_fits
#print axioms BGT.Gap.Power.Rotations.Sketch.dyadic_fits
#check BGT.Gap.Power.Rotations.Sketch.dyadic_pos
#print axioms BGT.Gap.Power.Rotations.Sketch.dyadic_pos
#check BGT.Gap.Power.Rotations.Sketch.dyadic_small
#print axioms BGT.Gap.Power.Rotations.Sketch.dyadic_small
#check BGT.Gap.Power.Rotations.Sketch.dyadic_step
#print axioms BGT.Gap.Power.Rotations.Sketch.dyadic_step
#check BGT.Gap.Power.Rotations.Sketch.inter_room
#print axioms BGT.Gap.Power.Rotations.Sketch.inter_room
#check BGT.Gap.Power.Rotations.Sketch.inter_step
#print axioms BGT.Gap.Power.Rotations.Sketch.inter_step
#check BGT.Gap.Power.Rotations.Sketch.last_room
#print axioms BGT.Gap.Power.Rotations.Sketch.last_room
#check BGT.Gap.Power.Rotations.Sketch.resolution_step
#print axioms BGT.Gap.Power.Rotations.Sketch.resolution_step
#check BGT.Gap.Power.Rotations.Sketch.length_margin
#print axioms BGT.Gap.Power.Rotations.Sketch.length_margin
#check BGT.Gap.Power.Rotations.Sketch.small_margin
#print axioms BGT.Gap.Power.Rotations.Sketch.small_margin
#check BGT.Gap.Power.Rotations.Sketch.track_margin
#print axioms BGT.Gap.Power.Rotations.Sketch.track_margin
#check BGT.Gap.Power.Rotations.Sketch.turn_word
#print axioms BGT.Gap.Power.Rotations.Sketch.turn_word
#check BGT.Gap.Power.Rotations.Sketch.mean_part
#print axioms BGT.Gap.Power.Rotations.Sketch.mean_part
#check BGT.Gap.Power.Rotations.Sketch.plane_loss
#print axioms BGT.Gap.Power.Rotations.Sketch.plane_loss
#check BGT.Gap.Power.four_square_large
#print axioms BGT.Gap.Power.four_square_large
#check BGT.Gap.Power.initialDim_large
#print axioms BGT.Gap.Power.initialDim_large
#check BGT.Gap.Power.initialLevel_large
#print axioms BGT.Gap.Power.initialLevel_large
#check BGT.Gap.Power.Rotations.Sketch.Ready.scaled_packing
#print axioms BGT.Gap.Power.Rotations.Sketch.Ready.scaled_packing
#check BGT.Gap.Power.Rotations.Sketch.openIndex_range
#print axioms BGT.Gap.Power.Rotations.Sketch.openIndex_range
#check BGT.Gap.Power.Rotations.Sketch.openStart_range
#print axioms BGT.Gap.Power.Rotations.Sketch.openStart_range
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.does_hit
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.does_hit
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.misses_size
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.misses_size
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.sampling_rate
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.sampling_rate
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.tests_small
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.tests_small
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.visit_size
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.visit_size
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.visits
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.visits
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.bin_price
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.bin_price
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.power_two
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.power_two
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.test_count
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.test_count
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.tests_fit
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.tests_fit
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.width_le
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.width_le
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.width_pos
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.width_pos
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.arc_sparse
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.arc_sparse
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.large_tower
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.large_tower
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.screen_price
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.screen_price
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.weighted_divisor_limit
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.weighted_divisor_limit
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.score_floor
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.score_floor
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.score_lower
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.score_lower
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.weighted_cost
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.weighted_cost
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.initial_order
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.initial_order
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.local_bound
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.local_bound
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.local_clear
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.local_clear
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.quality_le
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.quality_le
#check BGT.Gap.Power.Rotations.Sketch.balancedLength_pos
#print axioms BGT.Gap.Power.Rotations.Sketch.balancedLength_pos
#check BGT.Gap.Power.Rotations.Sketch.twin_arithmetic
#print axioms BGT.Gap.Power.Rotations.Sketch.twin_arithmetic
#check BGT.Gap.Power.Rotations.Sketch.twin_headroom
#print axioms BGT.Gap.Power.Rotations.Sketch.twin_headroom
#check BGT.Gap.Power.Rotations.Sketch.moment_order_base
#print axioms BGT.Gap.Power.Rotations.Sketch.moment_order_base
#check BGT.Gap.Power.Rotations.Sketch.spread_degree_sq
#print axioms BGT.Gap.Power.Rotations.Sketch.spread_degree_sq
#check BGT.Gap.Power.Rotations.Sketch.removal_factor
#print axioms BGT.Gap.Power.Rotations.Sketch.removal_factor
#check BGT.Gap.Power.Rotations.Sketch.removal_limit
#print axioms BGT.Gap.Power.Rotations.Sketch.removal_limit
#check BGT.Gap.Power.Rotations.Sketch.powerLength_hi
#print axioms BGT.Gap.Power.Rotations.Sketch.powerLength_hi
#check BGT.Gap.Power.Rotations.Sketch.powerLength_lo
#print axioms BGT.Gap.Power.Rotations.Sketch.powerLength_lo
#check BGT.Gap.Power.Rotations.Sketch.upper_band
#print axioms BGT.Gap.Power.Rotations.Sketch.upper_band
#check BGT.Gap.Power.Rotations.Sketch.adjusted_cut
#print axioms BGT.Gap.Power.Rotations.Sketch.adjusted_cut
#check BGT.Gap.Power.Rotations.Sketch.adjusted_difference
#print axioms BGT.Gap.Power.Rotations.Sketch.adjusted_difference
#check BGT.Gap.Power.Rotations.Sketch.adjusted_symmetric
#print axioms BGT.Gap.Power.Rotations.Sketch.adjusted_symmetric
#check BGT.Gap.Power.Rotations.Sketch.projected_sample
#print axioms BGT.Gap.Power.Rotations.Sketch.projected_sample
#check BGT.Gap.Power.Rotations.Sketch.back_entry_row
#print axioms BGT.Gap.Power.Rotations.Sketch.back_entry_row
#check BGT.Gap.Power.Rotations.Sketch.back_pair_row
#print axioms BGT.Gap.Power.Rotations.Sketch.back_pair_row
#check BGT.Gap.Power.Rotations.Sketch.bracket_row
#print axioms BGT.Gap.Power.Rotations.Sketch.bracket_row
#check BGT.Gap.Power.Rotations.Sketch.restricted_bracket_bound
#print axioms BGT.Gap.Power.Rotations.Sketch.restricted_bracket_bound
#check BGT.Gap.Power.Rotations.Sketch.back_chain
#print axioms BGT.Gap.Power.Rotations.Sketch.back_chain
#check BGT.Gap.Power.Rotations.Sketch.draws_comm
#print axioms BGT.Gap.Power.Rotations.Sketch.draws_comm
#check BGT.Gap.Power.Rotations.Sketch.shift_bracket
#print axioms BGT.Gap.Power.Rotations.Sketch.shift_bracket
#check BGT.Gap.Power.Rotations.Sketch.shift_second
#print axioms BGT.Gap.Power.Rotations.Sketch.shift_second
#check BGT.Gap.Power.Rotations.Sketch.test_back
#print axioms BGT.Gap.Power.Rotations.Sketch.test_back
#check BGT.Gap.Power.Rotations.Sketch.test_bracket_first
#print axioms BGT.Gap.Power.Rotations.Sketch.test_bracket_first
#check BGT.Gap.Power.Rotations.Sketch.test_bracket_second
#print axioms BGT.Gap.Power.Rotations.Sketch.test_bracket_second
#check BGT.Gap.Power.Rotations.Sketch.test_delta
#print axioms BGT.Gap.Power.Rotations.Sketch.test_delta
#check BGT.Gap.Power.Rotations.Sketch.SafeFamily.cheap_count
#print axioms BGT.Gap.Power.Rotations.Sketch.SafeFamily.cheap_count
#check BGT.Gap.Power.Rotations.Sketch.Common.thin
#print axioms BGT.Gap.Power.Rotations.Sketch.Common.thin
#check BGT.Gap.Power.Rotations.Sketch.common_budget
#print axioms BGT.Gap.Power.Rotations.Sketch.common_budget
#check BGT.Gap.Power.Rotations.Sketch.Ready.common
#print axioms BGT.Gap.Power.Rotations.Sketch.Ready.common
#check BGT.Gap.Power.Rotations.Sketch.Ready.common_family
#print axioms BGT.Gap.Power.Rotations.Sketch.Ready.common_family
#check BGT.Gap.Power.Rotations.Sketch.Ready.common_orbit
#print axioms BGT.Gap.Power.Rotations.Sketch.Ready.common_orbit
#check BGT.Gap.Power.Rotations.Sketch.core_average
#print axioms BGT.Gap.Power.Rotations.Sketch.core_average
#check BGT.Gap.Power.Rotations.Sketch.CoreGuard.cluster
#print axioms BGT.Gap.Power.Rotations.Sketch.CoreGuard.cluster
#check BGT.Gap.Power.Rotations.Sketch.CoreGuard.phase
#print axioms BGT.Gap.Power.Rotations.Sketch.CoreGuard.phase
#check BGT.Gap.Power.Rotations.Sketch.CoreGuard.subset
#print axioms BGT.Gap.Power.Rotations.Sketch.CoreGuard.subset
#check BGT.Gap.Power.Rotations.Sketch.CoreGuard.charge
#print axioms BGT.Gap.Power.Rotations.Sketch.CoreGuard.charge
#check BGT.Gap.Power.Rotations.Sketch.CoreAccess.common
#print axioms BGT.Gap.Power.Rotations.Sketch.CoreAccess.common
#check BGT.Gap.Power.Rotations.Sketch.common_cost
#print axioms BGT.Gap.Power.Rotations.Sketch.common_cost
#check BGT.Gap.Power.Rotations.Sketch.common_total
#print axioms BGT.Gap.Power.Rotations.Sketch.common_total
#check BGT.Gap.Power.Rotations.Sketch.core_lengths
#print axioms BGT.Gap.Power.Rotations.Sketch.core_lengths
#check BGT.Gap.Power.Rotations.Sketch.blend_energy
#print axioms BGT.Gap.Power.Rotations.Sketch.blend_energy
#check BGT.Gap.Power.Rotations.Sketch.blend_save
#print axioms BGT.Gap.Power.Rotations.Sketch.blend_save
#check BGT.Gap.Power.Rotations.Sketch.blend_step
#print axioms BGT.Gap.Power.Rotations.Sketch.blend_step
#check BGT.Gap.Power.Rotations.Sketch.norm_lt_vec
#print axioms BGT.Gap.Power.Rotations.Sketch.norm_lt_vec
#check BGT.Gap.Power.Rotations.Sketch.NearOn.mult
#print axioms BGT.Gap.Power.Rotations.Sketch.NearOn.mult
#check BGT.Gap.Power.Rotations.Sketch.NearOn.realign
#print axioms BGT.Gap.Power.Rotations.Sketch.NearOn.realign
#check BGT.Gap.Power.Rotations.Sketch.NearOn.translate
#print axioms BGT.Gap.Power.Rotations.Sketch.NearOn.translate
#check BGT.Gap.Power.Rotations.Sketch.scalar_norm_on_unit
#print axioms BGT.Gap.Power.Rotations.Sketch.scalar_norm_on_unit
#check BGT.Gap.Power.Rotations.Sketch.core_compression
#print axioms BGT.Gap.Power.Rotations.Sketch.core_compression
#check BGT.Gap.Power.Rotations.Sketch.core_cut
#print axioms BGT.Gap.Power.Rotations.Sketch.core_cut
#check BGT.Gap.Power.Rotations.Sketch.core_right
#print axioms BGT.Gap.Power.Rotations.Sketch.core_right
#check BGT.Gap.Power.Rotations.Sketch.coreH_cast
#print axioms BGT.Gap.Power.Rotations.Sketch.coreH_cast
#check BGT.Gap.Power.Rotations.Sketch.coreM_cast
#print axioms BGT.Gap.Power.Rotations.Sketch.coreM_cast
#check BGT.Gap.Power.Rotations.Sketch.core_limit
#print axioms BGT.Gap.Power.Rotations.Sketch.core_limit
#check BGT.Gap.Power.Rotations.Sketch.core_many
#print axioms BGT.Gap.Power.Rotations.Sketch.core_many
#check BGT.Gap.Power.Rotations.Sketch.core_room
#print axioms BGT.Gap.Power.Rotations.Sketch.core_room
#check BGT.Gap.Power.Rotations.Sketch.core_walk
#print axioms BGT.Gap.Power.Rotations.Sketch.core_walk
#check BGT.Gap.Power.Rotations.Sketch.NearOn.arc
#print axioms BGT.Gap.Power.Rotations.Sketch.NearOn.arc
#check BGT.Gap.Power.Rotations.Sketch.NearOn.energy
#print axioms BGT.Gap.Power.Rotations.Sketch.NearOn.energy
#check BGT.Gap.Power.Rotations.Sketch.CoreAccess.one
#print axioms BGT.Gap.Power.Rotations.Sketch.CoreAccess.one
#check BGT.Gap.Power.Rotations.Sketch.CoreAccess.subset
#print axioms BGT.Gap.Power.Rotations.Sketch.CoreAccess.subset
#check BGT.Gap.Power.Rotations.Sketch.CoreAccess.words
#print axioms BGT.Gap.Power.Rotations.Sketch.CoreAccess.words
#check BGT.Gap.Power.Rotations.Sketch.early_drop
#print axioms BGT.Gap.Power.Rotations.Sketch.early_drop
#check BGT.Gap.Power.Rotations.Sketch.early_linear
#print axioms BGT.Gap.Power.Rotations.Sketch.early_linear
#check BGT.Gap.Power.Rotations.Sketch.early_repeat
#print axioms BGT.Gap.Power.Rotations.Sketch.early_repeat
#check BGT.Gap.Power.Rotations.Sketch.bracket_budget
#print axioms BGT.Gap.Power.Rotations.Sketch.bracket_budget
#check BGT.Gap.Power.Rotations.Sketch.finite_from_list
#print axioms BGT.Gap.Power.Rotations.Sketch.finite_from_list
#check BGT.Gap.Power.Rotations.Sketch.draws_sum
#print axioms BGT.Gap.Power.Rotations.Sketch.draws_sum
#check BGT.Gap.Power.Rotations.Sketch.evaluation_bound
#print axioms BGT.Gap.Power.Rotations.Sketch.evaluation_bound
#check BGT.Gap.Power.Rotations.Sketch.two_draw_eval
#print axioms BGT.Gap.Power.Rotations.Sketch.two_draw_eval
#check BGT.Gap.Power.Rotations.Sketch.square_record_rank
#print axioms BGT.Gap.Power.Rotations.Sketch.square_record_rank
#check BGT.Gap.Power.Rotations.Sketch.square_record_small
#print axioms BGT.Gap.Power.Rotations.Sketch.square_record_small
#check BGT.Gap.Power.Rotations.Sketch.square_record_sub
#print axioms BGT.Gap.Power.Rotations.Sketch.square_record_sub
#check BGT.Gap.Power.Rotations.Sketch.GoodColumns.left
#print axioms BGT.Gap.Power.Rotations.Sketch.GoodColumns.left
#check BGT.Gap.Power.Rotations.Sketch.GoodColumns.perturb
#print axioms BGT.Gap.Power.Rotations.Sketch.GoodColumns.perturb
#check BGT.Gap.Power.Rotations.Sketch.GoodColumns.unbase
#print axioms BGT.Gap.Power.Rotations.Sketch.GoodColumns.unbase
#check BGT.Gap.Power.Rotations.Sketch.field_free_full
#print axioms BGT.Gap.Power.Rotations.Sketch.field_free_full
#check BGT.Gap.Power.Rotations.Sketch.fit_arithmetic
#print axioms BGT.Gap.Power.Rotations.Sketch.fit_arithmetic
#check BGT.Gap.Power.Rotations.Sketch.fitted_cost
#print axioms BGT.Gap.Power.Rotations.Sketch.fitted_cost
#check BGT.Gap.Power.Rotations.Sketch.fitted_cut
#print axioms BGT.Gap.Power.Rotations.Sketch.fitted_cut
#check BGT.Gap.Power.Rotations.Sketch.combined_fitted_scale
#print axioms BGT.Gap.Power.Rotations.Sketch.combined_fitted_scale
#check BGT.Gap.Power.Rotations.Sketch.fitted_rank
#print axioms BGT.Gap.Power.Rotations.Sketch.fitted_rank
#check BGT.Gap.Power.Rotations.Sketch.fitted_scale
#print axioms BGT.Gap.Power.Rotations.Sketch.fitted_scale
#check BGT.Gap.Power.Rotations.Sketch.sampled_fitted
#print axioms BGT.Gap.Power.Rotations.Sketch.sampled_fitted
#check BGT.Gap.Power.Rotations.Sketch.fitted_order_sum
#print axioms BGT.Gap.Power.Rotations.Sketch.fitted_order_sum
#check BGT.Gap.Power.Rotations.Sketch.fitted_tail_total
#print axioms BGT.Gap.Power.Rotations.Sketch.fitted_tail_total
#check BGT.Gap.Power.Rotations.Sketch.fitted_variance
#print axioms BGT.Gap.Power.Rotations.Sketch.fitted_variance
#check BGT.Gap.Power.Rotations.Sketch.Design.fine_compare
#print axioms BGT.Gap.Power.Rotations.Sketch.Design.fine_compare
#check BGT.Gap.Power.Rotations.Sketch.square_fee
#print axioms BGT.Gap.Power.Rotations.Sketch.square_fee
#check BGT.Gap.Power.Rotations.Sketch.square_step
#print axioms BGT.Gap.Power.Rotations.Sketch.square_step
#check BGT.Gap.Power.Rotations.Sketch.SparseAd.fixed_cell
#print axioms BGT.Gap.Power.Rotations.Sketch.SparseAd.fixed_cell
#check BGT.Gap.Power.Rotations.Sketch.SparseAd.fixed_orbit
#print axioms BGT.Gap.Power.Rotations.Sketch.SparseAd.fixed_orbit
#check BGT.Gap.Power.Rotations.Sketch.fixed_fit
#print axioms BGT.Gap.Power.Rotations.Sketch.fixed_fit
#check BGT.Gap.Power.Rotations.Sketch.fixed_rank_bound
#print axioms BGT.Gap.Power.Rotations.Sketch.fixed_rank_bound
#check BGT.Gap.Power.Rotations.Sketch.orbit_bound
#print axioms BGT.Gap.Power.Rotations.Sketch.orbit_bound
#check BGT.Gap.Power.Rotations.Sketch.Design.fixed_window
#print axioms BGT.Gap.Power.Rotations.Sketch.Design.fixed_window
#check BGT.Gap.Power.Rotations.Sketch.fixed_margin
#print axioms BGT.Gap.Power.Rotations.Sketch.fixed_margin
#check BGT.Gap.Power.Rotations.Sketch.long_peel
#print axioms BGT.Gap.Power.Rotations.Sketch.long_peel
#check BGT.Gap.Power.Rotations.Sketch.long_scale
#print axioms BGT.Gap.Power.Rotations.Sketch.long_scale
#check BGT.Gap.Power.Rotations.Sketch.long_arithmetic
#print axioms BGT.Gap.Power.Rotations.Sketch.long_arithmetic
#check BGT.Gap.Power.Rotations.Sketch.long_purity
#print axioms BGT.Gap.Power.Rotations.Sketch.long_purity
#check BGT.Gap.Power.Rotations.Sketch.bracket_at
#print axioms BGT.Gap.Power.Rotations.Sketch.bracket_at
#check BGT.Gap.Power.Rotations.Sketch.bracket_mixed
#print axioms BGT.Gap.Power.Rotations.Sketch.bracket_mixed
#check BGT.Gap.Power.Rotations.Sketch.swap_vanish
#print axioms BGT.Gap.Power.Rotations.Sketch.swap_vanish
#check BGT.Gap.Power.Rotations.Sketch.bracket_rectangle
#print axioms BGT.Gap.Power.Rotations.Sketch.bracket_rectangle
#check BGT.Gap.Power.Rotations.Sketch.four_entries
#print axioms BGT.Gap.Power.Rotations.Sketch.four_entries
#check BGT.Gap.Power.Rotations.Sketch.mixed_witness
#print axioms BGT.Gap.Power.Rotations.Sketch.mixed_witness
#check BGT.Gap.Power.Rotations.Sketch.drawn_gram
#print axioms BGT.Gap.Power.Rotations.Sketch.drawn_gram
#check BGT.Gap.Power.Rotations.Sketch.gram_cross
#print axioms BGT.Gap.Power.Rotations.Sketch.gram_cross
#check BGT.Gap.Power.Rotations.Sketch.two_draw_le
#print axioms BGT.Gap.Power.Rotations.Sketch.two_draw_le
#check BGT.Gap.Power.Rotations.Sketch.offLine_bounds
#print axioms BGT.Gap.Power.Rotations.Sketch.offLine_bounds
#check BGT.Gap.Power.Rotations.Sketch.offLine_fourth
#print axioms BGT.Gap.Power.Rotations.Sketch.offLine_fourth
#check BGT.Gap.Power.Rotations.Sketch.offLine_norm
#print axioms BGT.Gap.Power.Rotations.Sketch.offLine_norm
#check BGT.Gap.Power.Rotations.Sketch.guard_rank
#print axioms BGT.Gap.Power.Rotations.Sketch.guard_rank
#check BGT.Gap.Power.Rotations.Sketch.pair_perp
#print axioms BGT.Gap.Power.Rotations.Sketch.pair_perp
#check BGT.Gap.Power.Rotations.Sketch.triple_perp
#print axioms BGT.Gap.Power.Rotations.Sketch.triple_perp
#check BGT.Gap.Power.Rotations.Sketch.pulse_contradiction
#print axioms BGT.Gap.Power.Rotations.Sketch.pulse_contradiction
#check BGT.Gap.Power.Rotations.Sketch.pulse_scale
#print axioms BGT.Gap.Power.Rotations.Sketch.pulse_scale
#check BGT.Gap.Power.Rotations.Sketch.pulse_cut
#print axioms BGT.Gap.Power.Rotations.Sketch.pulse_cut
#check BGT.Gap.Power.Rotations.Sketch.pulse_room
#print axioms BGT.Gap.Power.Rotations.Sketch.pulse_room
#check BGT.Gap.Power.Rotations.Sketch.offset_adj_error
#print axioms BGT.Gap.Power.Rotations.Sketch.offset_adj_error
#check BGT.Gap.Power.Rotations.Sketch.pulse_bounds
#print axioms BGT.Gap.Power.Rotations.Sketch.pulse_bounds
#check BGT.Gap.Power.Rotations.Sketch.pulse_estimate
#print axioms BGT.Gap.Power.Rotations.Sketch.pulse_estimate
#check BGT.Gap.Power.Rotations.Sketch.pulse_fourth
#print axioms BGT.Gap.Power.Rotations.Sketch.pulse_fourth
#check BGT.Gap.Power.Rotations.Sketch.pulse_large
#print axioms BGT.Gap.Power.Rotations.Sketch.pulse_large
#check BGT.Gap.Power.Rotations.Sketch.tower_steps
#print axioms BGT.Gap.Power.Rotations.Sketch.tower_steps
#check BGT.Gap.Power.Rotations.Sketch.tower_times
#print axioms BGT.Gap.Power.Rotations.Sketch.tower_times
#check BGT.Gap.Power.Rotations.Sketch.tower_up
#print axioms BGT.Gap.Power.Rotations.Sketch.tower_up
#check BGT.Gap.Power.Rotations.Sketch.PulseData.control
#print axioms BGT.Gap.Power.Rotations.Sketch.PulseData.control
#check BGT.Gap.Power.Rotations.Sketch.no_strong_entry
#print axioms BGT.Gap.Power.Rotations.Sketch.no_strong_entry
#check BGT.Gap.Power.Rotations.Sketch.pulse_digit_max
#print axioms BGT.Gap.Power.Rotations.Sketch.pulse_digit_max
#check BGT.Gap.Power.Rotations.Sketch.pulse_digit_room
#print axioms BGT.Gap.Power.Rotations.Sketch.pulse_digit_room
#check BGT.Gap.Power.Rotations.Sketch.PulseData.iterate
#print axioms BGT.Gap.Power.Rotations.Sketch.PulseData.iterate
#check BGT.Gap.Power.Rotations.Sketch.pulse_word
#print axioms BGT.Gap.Power.Rotations.Sketch.pulse_word
#check BGT.Gap.Power.Rotations.Sketch.pulse_factor
#print axioms BGT.Gap.Power.Rotations.Sketch.pulse_factor
#check BGT.Gap.Power.Rotations.Sketch.pulse_limit
#print axioms BGT.Gap.Power.Rotations.Sketch.pulse_limit
#check BGT.Gap.Power.Rotations.Sketch.pulse_upper
#print axioms BGT.Gap.Power.Rotations.Sketch.pulse_upper
#check BGT.Gap.Power.Rotations.Sketch.pulse_width
#print axioms BGT.Gap.Power.Rotations.Sketch.pulse_width
#check BGT.Gap.Power.Rotations.Sketch.pulse_digits
#print axioms BGT.Gap.Power.Rotations.Sketch.pulse_digits
#check BGT.Gap.Power.Rotations.Sketch.pulse_parameters
#print axioms BGT.Gap.Power.Rotations.Sketch.pulse_parameters
#check BGT.Gap.Power.Rotations.Sketch.tower_margin
#print axioms BGT.Gap.Power.Rotations.Sketch.tower_margin
#check BGT.Gap.Power.Rotations.Sketch.back_bound
#print axioms BGT.Gap.Power.Rotations.Sketch.back_bound
#check BGT.Gap.Power.Rotations.Sketch.back_sub
#print axioms BGT.Gap.Power.Rotations.Sketch.back_sub
#check BGT.Gap.Power.Rotations.Sketch.lie_span
#print axioms BGT.Gap.Power.Rotations.Sketch.lie_span
#check BGT.Gap.Power.Rotations.Sketch.pulse_norm_mul
#print axioms BGT.Gap.Power.Rotations.Sketch.pulse_norm_mul
#check BGT.Gap.Power.Rotations.Sketch.pulse_remainder
#print axioms BGT.Gap.Power.Rotations.Sketch.pulse_remainder
#check BGT.Gap.Power.Rotations.Sketch.reverse_adj
#print axioms BGT.Gap.Power.Rotations.Sketch.reverse_adj
#check BGT.Gap.Power.Rotations.Sketch.shift_back
#print axioms BGT.Gap.Power.Rotations.Sketch.shift_back
#check BGT.Gap.Power.Rotations.Sketch.shift_inverse
#print axioms BGT.Gap.Power.Rotations.Sketch.shift_inverse
#check BGT.Gap.Power.Rotations.Sketch.shifted_commutator
#print axioms BGT.Gap.Power.Rotations.Sketch.shifted_commutator
#check BGT.Gap.Power.Rotations.Sketch.Design.pulse_cap
#print axioms BGT.Gap.Power.Rotations.Sketch.Design.pulse_cap
#check BGT.Gap.Power.Rotations.Sketch.Design.pulse_data
#print axioms BGT.Gap.Power.Rotations.Sketch.Design.pulse_data
#check BGT.Gap.Power.Rotations.Sketch.Design.pulse_pairs
#print axioms BGT.Gap.Power.Rotations.Sketch.Design.pulse_pairs
#check BGT.Gap.Power.Rotations.Sketch.adj_back
#print axioms BGT.Gap.Power.Rotations.Sketch.adj_back
#check BGT.Gap.Power.Rotations.Sketch.adj_reflect
#print axioms BGT.Gap.Power.Rotations.Sketch.adj_reflect
#check BGT.Gap.Power.Rotations.Sketch.back_at
#print axioms BGT.Gap.Power.Rotations.Sketch.back_at
#check BGT.Gap.Power.Rotations.Sketch.guard_orthogonal
#print axioms BGT.Gap.Power.Rotations.Sketch.guard_orthogonal
#check BGT.Gap.Power.Rotations.Sketch.projected_guard
#print axioms BGT.Gap.Power.Rotations.Sketch.projected_guard
#check BGT.Gap.Power.Rotations.Sketch.reflect_at
#print axioms BGT.Gap.Power.Rotations.Sketch.reflect_at
#check BGT.Gap.Power.Rotations.Sketch.reflect_zero
#print axioms BGT.Gap.Power.Rotations.Sketch.reflect_zero
#check BGT.Gap.Power.Rotations.Sketch.swap_reflect
#print axioms BGT.Gap.Power.Rotations.Sketch.swap_reflect
#check BGT.Gap.Power.Rotations.Sketch.square_count
#print axioms BGT.Gap.Power.Rotations.Sketch.square_count
#check BGT.Gap.Power.Rotations.Sketch.square_op_norm
#print axioms BGT.Gap.Power.Rotations.Sketch.square_op_norm
#check BGT.Gap.Power.Rotations.Sketch.square_separate
#print axioms BGT.Gap.Power.Rotations.Sketch.square_separate
#check BGT.Gap.Power.Rotations.Sketch.square_net
#print axioms BGT.Gap.Power.Rotations.Sketch.square_net
#check BGT.Gap.Power.Rotations.Sketch.square_refine
#print axioms BGT.Gap.Power.Rotations.Sketch.square_refine
#check BGT.Gap.Power.Rotations.Sketch.fixed_columns
#print axioms BGT.Gap.Power.Rotations.Sketch.fixed_columns
#check BGT.Gap.Power.Rotations.Sketch.fixed_floor
#print axioms BGT.Gap.Power.Rotations.Sketch.fixed_floor
#check BGT.Gap.Power.Rotations.Sketch.fixed_pairs
#print axioms BGT.Gap.Power.Rotations.Sketch.fixed_pairs
#check BGT.Gap.Power.Rotations.Sketch.fixed_record
#print axioms BGT.Gap.Power.Rotations.Sketch.fixed_record
#check BGT.Gap.Power.Rotations.Sketch.fixed_upper
#print axioms BGT.Gap.Power.Rotations.Sketch.fixed_upper
#check BGT.Gap.Power.Rotations.Sketch.fixed_width
#print axioms BGT.Gap.Power.Rotations.Sketch.fixed_width
#check BGT.Gap.Power.Rotations.Sketch.turns_bound
#print axioms BGT.Gap.Power.Rotations.Sketch.turns_bound
#check BGT.Gap.Power.Rotations.Sketch.turns_fee
#print axioms BGT.Gap.Power.Rotations.Sketch.turns_fee
#check BGT.Gap.Power.Rotations.Sketch.turns_fit
#print axioms BGT.Gap.Power.Rotations.Sketch.turns_fit
#check BGT.Gap.Power.Rotations.Sketch.turns_target
#print axioms BGT.Gap.Power.Rotations.Sketch.turns_target
#check BGT.Gap.Power.Rotations.Sketch.PulseData.propagate
#print axioms BGT.Gap.Power.Rotations.Sketch.PulseData.propagate
#check BGT.Gap.Power.Rotations.Sketch.StrongEntry.column
#print axioms BGT.Gap.Power.Rotations.Sketch.StrongEntry.column
#check BGT.Gap.Power.Rotations.Sketch.focus_basis
#print axioms BGT.Gap.Power.Rotations.Sketch.focus_basis
#check BGT.Gap.Power.Rotations.Sketch.focus_pure
#print axioms BGT.Gap.Power.Rotations.Sketch.focus_pure
#check BGT.Gap.Power.Rotations.Sketch.first_pure
#print axioms BGT.Gap.Power.Rotations.Sketch.first_pure
#check BGT.Gap.Power.Rotations.Sketch.proj_slot_dist
#print axioms BGT.Gap.Power.Rotations.Sketch.proj_slot_dist
#check BGT.Gap.Power.Rotations.Sketch.proj_slot_loss
#print axioms BGT.Gap.Power.Rotations.Sketch.proj_slot_loss
#check BGT.Gap.Power.Rotations.Sketch.proj_slot_test
#print axioms BGT.Gap.Power.Rotations.Sketch.proj_slot_test
#check BGT.Gap.Power.Rotations.Sketch.proj_slots
#print axioms BGT.Gap.Power.Rotations.Sketch.proj_slots
#check BGT.Gap.Power.Rotations.Sketch.square_loss
#print axioms BGT.Gap.Power.Rotations.Sketch.square_loss
#check BGT.Gap.Power.Rotations.Sketch.test_orders
#print axioms BGT.Gap.Power.Rotations.Sketch.test_orders
#check BGT.Gap.Power.Rotations.Sketch.ShortTail.light
#print axioms BGT.Gap.Power.Rotations.Sketch.ShortTail.light
#check BGT.Gap.Power.Rotations.Sketch.SquaresBias.lower
#print axioms BGT.Gap.Power.Rotations.Sketch.SquaresBias.lower
#check BGT.Gap.Power.Rotations.Sketch.SquaresBias.real
#print axioms BGT.Gap.Power.Rotations.Sketch.SquaresBias.real
#check BGT.Gap.Power.Rotations.Sketch.SquaresBias.upper
#print axioms BGT.Gap.Power.Rotations.Sketch.SquaresBias.upper
#check BGT.Gap.Power.Rotations.Sketch.commutator_first
#print axioms BGT.Gap.Power.Rotations.Sketch.commutator_first
#check BGT.Gap.Power.Rotations.Sketch.commutator_tail
#print axioms BGT.Gap.Power.Rotations.Sketch.commutator_tail
#check BGT.Gap.Power.Rotations.Sketch.real_le_bias
#print axioms BGT.Gap.Power.Rotations.Sketch.real_le_bias
#check BGT.Gap.Power.Rotations.Sketch.frame_large
#print axioms BGT.Gap.Power.Rotations.Sketch.frame_large
#check BGT.Gap.Power.Rotations.Sketch.frame_left
#print axioms BGT.Gap.Power.Rotations.Sketch.frame_left
#check BGT.Gap.Power.Rotations.Sketch.frame_pair
#print axioms BGT.Gap.Power.Rotations.Sketch.frame_pair
#check BGT.Gap.Power.Rotations.Sketch.frame_right
#print axioms BGT.Gap.Power.Rotations.Sketch.frame_right
#check BGT.Gap.Power.Rotations.Sketch.frame_small
#print axioms BGT.Gap.Power.Rotations.Sketch.frame_small
#check BGT.Gap.Power.Rotations.Sketch.frame_square
#print axioms BGT.Gap.Power.Rotations.Sketch.frame_square
#check BGT.Gap.Power.Rotations.Sketch.frame_sub
#print axioms BGT.Gap.Power.Rotations.Sketch.frame_sub
#check BGT.Gap.Power.Rotations.Sketch.frame_unit
#print axioms BGT.Gap.Power.Rotations.Sketch.frame_unit
#check BGT.Gap.Power.Rotations.Sketch.vec_scale
#print axioms BGT.Gap.Power.Rotations.Sketch.vec_scale
#check BGT.Gap.Power.Rotations.Sketch.vec_square
#print axioms BGT.Gap.Power.Rotations.Sketch.vec_square
#check BGT.Gap.Power.Rotations.Sketch.vec_to_frame
#print axioms BGT.Gap.Power.Rotations.Sketch.vec_to_frame
#check BGT.Gap.Power.Rotations.Sketch.vec_trace
#print axioms BGT.Gap.Power.Rotations.Sketch.vec_trace
#check BGT.Gap.Power.Rotations.Sketch.small_singular
#print axioms BGT.Gap.Power.Rotations.Sketch.small_singular
#check BGT.Gap.Power.Rotations.Sketch.tail_op
#print axioms BGT.Gap.Power.Rotations.Sketch.tail_op
#check BGT.Gap.Power.Rotations.Sketch.Disc.Light.column
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.Light.column
#check BGT.Gap.Power.Rotations.Sketch.Disc.Light.pairs
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.Light.pairs
#check BGT.Gap.Power.Rotations.Sketch.ad_diag
#print axioms BGT.Gap.Power.Rotations.Sketch.ad_diag
#check BGT.Gap.Power.Rotations.Sketch.ad_diagonal
#print axioms BGT.Gap.Power.Rotations.Sketch.ad_diagonal
#check BGT.Gap.Power.Rotations.Sketch.ad_entry
#print axioms BGT.Gap.Power.Rotations.Sketch.ad_entry
#check BGT.Gap.Power.Rotations.Sketch.ad_flip
#print axioms BGT.Gap.Power.Rotations.Sketch.ad_flip
#check BGT.Gap.Power.Rotations.Sketch.Disc.Light.trace_bound
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.Light.trace_bound
#check BGT.Gap.Power.Rotations.Sketch.adAverage_square
#print axioms BGT.Gap.Power.Rotations.Sketch.adAverage_square
#check BGT.Gap.Power.Rotations.Sketch.adSum_square
#print axioms BGT.Gap.Power.Rotations.Sketch.adSum_square
#check BGT.Gap.Power.Rotations.Sketch.realTr_scale_square
#print axioms BGT.Gap.Power.Rotations.Sketch.realTr_scale_square
#check BGT.Gap.Power.Rotations.Sketch.sample_floor
#print axioms BGT.Gap.Power.Rotations.Sketch.sample_floor
#check BGT.Gap.Power.Rotations.Sketch.prefix_cost
#print axioms BGT.Gap.Power.Rotations.Sketch.prefix_cost
#check BGT.Gap.Power.Rotations.Sketch.projected_level
#print axioms BGT.Gap.Power.Rotations.Sketch.projected_level
#check BGT.Gap.Power.Rotations.Sketch.Disc.abel
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.abel
#check BGT.Gap.Power.Rotations.Sketch.Disc.poly_append
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.poly_append
#check BGT.Gap.Power.Rotations.Sketch.Disc.poly_succ
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.poly_succ
#check BGT.Gap.Power.Rotations.Sketch.Disc.Round.advance
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.Round.advance
#check BGT.Gap.Power.Rotations.Sketch.Disc.Round.head
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.Round.head
#check BGT.Gap.Power.Rotations.Sketch.Disc.advance_eq
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.advance_eq
#check BGT.Gap.Power.Rotations.Sketch.Disc.Maximal.join
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.Maximal.join
#check BGT.Gap.Power.Rotations.Sketch.Disc.joined_left
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.joined_left
#check BGT.Gap.Power.Rotations.Sketch.Disc.joined_right
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.joined_right
#check BGT.Gap.Power.Rotations.Sketch.Disc.joined_sum
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.joined_sum
#check BGT.Gap.Power.Rotations.Sketch.Disc.Tiny.block_norm
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.Tiny.block_norm
#check BGT.Gap.Power.Rotations.Sketch.Disc.Tiny.rect_norm
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.Tiny.rect_norm
#check BGT.Gap.Power.Rotations.Sketch.Disc.Charge.and
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.Charge.and
#check BGT.Gap.Power.Rotations.Sketch.Disc.Charge.mono
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.Charge.mono
#check BGT.Gap.Power.Rotations.Sketch.Disc.four_charge
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.four_charge
#check BGT.Gap.Power.Rotations.Sketch.Disc.row_charge
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.row_charge
#check BGT.Gap.Power.Rotations.Sketch.Disc.sum_charge
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.sum_charge
#check BGT.Gap.Power.Rotations.Sketch.Disc.clean_cost
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.clean_cost
#check BGT.Gap.Power.Rotations.Sketch.Disc.regular_clean
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.regular_clean
#check BGT.Gap.Power.Rotations.Sketch.Disc.dominated.bound
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.dominated.bound
#check BGT.Gap.Power.Rotations.Sketch.Disc.split_parts
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.split_parts
#check BGT.Gap.Power.Rotations.Sketch.Disc.screened_grid
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.screened_grid
#check BGT.Gap.Power.Rotations.Sketch.Disc.tested_row
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.tested_row
#check BGT.Gap.Power.Rotations.Sketch.Disc.tested_small
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.tested_small
#check BGT.Gap.Power.Rotations.Sketch.Disc.Tiny.all_rows
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.Tiny.all_rows
#check BGT.Gap.Power.Rotations.Sketch.Disc.Tiny.one_row
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.Tiny.one_row
#check BGT.Gap.Power.Rotations.Sketch.Disc.high_end
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.high_end
#check BGT.Gap.Power.Rotations.Sketch.Disc.realPoly_sub
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.realPoly_sub
#check BGT.Gap.Power.Rotations.Sketch.Disc.tol_pos
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.tol_pos
#check BGT.Gap.Power.Rotations.Sketch.Disc.entry_complex
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.entry_complex
#check BGT.Gap.Power.Rotations.Sketch.Disc.regular_difference
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.regular_difference
#check BGT.Gap.Power.Rotations.Sketch.Disc.residual_complex
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.residual_complex
#check BGT.Gap.Power.Rotations.Sketch.Disc.commute_row
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.commute_row
#check BGT.Gap.Power.Rotations.Sketch.Disc.ctau_row
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.ctau_row
#check BGT.Gap.Power.Rotations.Sketch.Disc.left_dominate
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.left_dominate
#check BGT.Gap.Power.Rotations.Sketch.Disc.right_dominate
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.right_dominate
#check BGT.Gap.Power.Rotations.Sketch.Disc.power_eval
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.power_eval
#check BGT.Gap.Power.Rotations.Sketch.Disc.signal_energy
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.signal_energy
#check BGT.Gap.Power.Rotations.Sketch.Disc.signal_light
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.signal_light
#check BGT.Gap.Power.Rotations.Sketch.Disc.good_signal
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.good_signal
#check BGT.Gap.Power.Rotations.Sketch.Disc.small_inside
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.small_inside
#check BGT.Gap.Power.Rotations.Sketch.Disc.Tiny.col
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.Tiny.col
#check BGT.Gap.Power.Rotations.Sketch.Disc.Tiny.gram
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.Tiny.gram
#check BGT.Gap.Power.Rotations.Sketch.Disc.corr_flip
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.corr_flip
#check BGT.Gap.Power.Rotations.Sketch.Disc.corr_move
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.corr_move
#check BGT.Gap.Power.Rotations.Sketch.Disc.corr_upper
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.corr_upper
#check BGT.Gap.Power.Rotations.Sketch.Disc.grid_add
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.grid_add
#check BGT.Gap.Power.Rotations.Sketch.Disc.grid_of_sum
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.grid_of_sum
#check BGT.Gap.Power.Rotations.Sketch.Disc.grid_pair
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.grid_pair
#check BGT.Gap.Power.Rotations.Sketch.Disc.grid_residual
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.grid_residual
#check BGT.Gap.Power.Rotations.Sketch.Disc.grid_scale
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.grid_scale
#check BGT.Gap.Power.Rotations.Sketch.Disc.grid_sub
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.grid_sub
#check BGT.Gap.Power.Rotations.Sketch.Disc.grid_estimate
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.grid_estimate
#check BGT.Gap.Power.Rotations.Sketch.Disc.Fence.and
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.Fence.and
#check BGT.Gap.Power.Rotations.Sketch.Disc.Fence.conjugate
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.Fence.conjugate
#check BGT.Gap.Power.Rotations.Sketch.Disc.Fence.travel
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.Fence.travel
#check BGT.Gap.Power.Rotations.Sketch.Disc.round_fence
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.round_fence
#check BGT.Gap.Power.Rotations.Sketch.Disc.large_tail
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.large_tail
#check BGT.Gap.Power.Rotations.Sketch.Disc.last
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.last
#check BGT.Gap.Power.Rotations.Sketch.Disc.left_bounds
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.left_bounds
#check BGT.Gap.Power.Rotations.Sketch.Disc.outer_bound
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.outer_bound
#check BGT.Gap.Power.Rotations.Sketch.Disc.orders_cost
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.orders_cost
#check BGT.Gap.Power.Rotations.Sketch.Disc.pair_bound
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.pair_bound
#check BGT.Gap.Power.Rotations.Sketch.Disc.pairing
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.pairing
#check BGT.Gap.Power.Rotations.Sketch.Disc.tested_eq
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.tested_eq
#check BGT.Gap.Power.Rotations.Sketch.Disc.parseval
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.parseval
#check BGT.Gap.Power.Rotations.Sketch.Disc.phase_monomial
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.phase_monomial
#check BGT.Gap.Power.Rotations.Sketch.Disc.multiply_conj
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.multiply_conj
#check BGT.Gap.Power.Rotations.Sketch.Disc.phase_norm
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.phase_norm
#check BGT.Gap.Power.Rotations.Sketch.Disc.phase_sum
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.phase_sum
#check BGT.Gap.Power.Rotations.Sketch.Disc.primitive
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.primitive
#check BGT.Gap.Power.Rotations.Sketch.Disc.unit_square
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.unit_square
#check BGT.Gap.Power.Rotations.Sketch.Disc.window_powers
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.window_powers
#check BGT.Gap.Power.Rotations.Sketch.Disc.within_tol
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.within_tol
#check BGT.Gap.Power.Rotations.Sketch.Disc.OnRadius.conjugate
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.OnRadius.conjugate
#check BGT.Gap.Power.Rotations.Sketch.Disc.realPoly_conj
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.realPoly_conj
#check BGT.Gap.Power.Rotations.Sketch.Disc.radial_point
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.radial_point
#check BGT.Gap.Power.Rotations.Sketch.Disc.radius_tail
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.radius_tail
#check BGT.Gap.Power.Rotations.Sketch.Disc.next_bound
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.next_bound
#check BGT.Gap.Power.Rotations.Sketch.Disc.right_bounds
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.right_bounds
#check BGT.Gap.Power.Rotations.Sketch.Disc.Round.full
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.Round.full
#check BGT.Gap.Power.Rotations.Sketch.Disc.Round.next
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.Round.next
#check BGT.Gap.Power.Rotations.Sketch.Disc.endpoint
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.endpoint
#check BGT.Gap.Power.Rotations.Sketch.Disc.row_zero
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.row_zero
#check BGT.Gap.Power.Rotations.Sketch.Disc.certify
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.certify
#check BGT.Gap.Power.Rotations.Sketch.Disc.Tiny.low
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.Tiny.low
#check BGT.Gap.Power.Rotations.Sketch.Disc.place_forward
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.place_forward
#check BGT.Gap.Power.Rotations.Sketch.Disc.place_norm
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.place_norm
#check BGT.Gap.Power.Rotations.Sketch.Disc.shifted
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.shifted
#check BGT.Gap.Power.Rotations.Sketch.Disc.coeff_dom
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.coeff_dom
#check BGT.Gap.Power.Rotations.Sketch.Disc.coeff_le
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.coeff_le
#check BGT.Gap.Power.Rotations.Sketch.Disc.signal_control
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.signal_control
#check BGT.Gap.Power.Rotations.Sketch.Disc.Both.conjugate
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.Both.conjugate
#check BGT.Gap.Power.Rotations.Sketch.Disc.improve
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.improve
#check BGT.Gap.Power.Rotations.Sketch.Disc.travel
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.travel
#check BGT.Gap.Power.Rotations.Sketch.Disc.weak_origin
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.weak_origin
#check BGT.Gap.Power.Rotations.Sketch.Disc.diagonal
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.diagonal
#check BGT.Gap.Power.Rotations.Sketch.Disc.grid_low
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.grid_low
#check BGT.Gap.Power.Rotations.Sketch.Disc.triangle
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.triangle
#check BGT.Gap.Power.Rotations.Sketch.Disc.Tiny.uniform
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.Tiny.uniform
#check BGT.Gap.Power.Rotations.Sketch.Disc.Tiny.packet_norm
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.Tiny.packet_norm
#check BGT.Gap.Power.Rotations.Sketch.Disc.Tiny.packet_pair
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.Tiny.packet_pair
#check BGT.Gap.Power.Rotations.Sketch.Disc.packet_inner
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.packet_inner
#check BGT.Gap.Power.Rotations.Sketch.Disc.Window.estimate
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.Window.estimate
#check BGT.Gap.Power.Rotations.Sketch.Disc.tiny_of_step
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.tiny_of_step
#check BGT.Gap.Power.Rotations.Sketch.Disc.Certified.commutator
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.Certified.commutator
#check BGT.Gap.Power.Rotations.Sketch.Disc.Certified.mixed
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.Certified.mixed
#check BGT.Gap.Power.Rotations.Sketch.CutGram.across
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.across
#check BGT.Gap.Power.Rotations.Sketch.CutGram.cross_sum
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.cross_sum
#check BGT.Gap.Power.Rotations.Sketch.CutGram.mirror_cross
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.mirror_cross
#check BGT.Gap.Power.Rotations.Sketch.CutGram.values_pos
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.values_pos
#check BGT.Gap.Power.Rotations.Sketch.CutGram.weight_double
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.weight_double
#check BGT.Gap.Power.Rotations.Sketch.CutGram.weight_faces
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.weight_faces
#check BGT.Gap.Power.Rotations.Sketch.CutGram.weight_incident
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.weight_incident
#check BGT.Gap.Power.Rotations.Sketch.CutGram.energy_sub
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.energy_sub
#check BGT.Gap.Power.Rotations.Sketch.CutGram.masked_estimate
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.masked_estimate
#check BGT.Gap.Power.Rotations.Sketch.CutGram.projected_large
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.projected_large
#check BGT.Gap.Power.Rotations.Sketch.CutGram.Aligned.count
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.Aligned.count
#check BGT.Gap.Power.Rotations.Sketch.CutGram.Aligned.left
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.Aligned.left
#check BGT.Gap.Power.Rotations.Sketch.CutGram.Aligned.right
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.Aligned.right
#check BGT.Gap.Power.Rotations.Sketch.CutGram.align
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.align
#check BGT.Gap.Power.Rotations.Sketch.CutGram.compress_bessel
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.compress_bessel
#check BGT.Gap.Power.Rotations.Sketch.CutGram.compress_energy
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.compress_energy
#check BGT.Gap.Power.Rotations.Sketch.CutGram.branch
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.branch
#check BGT.Gap.Power.Rotations.Sketch.CutGram.incident_omit_pos
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.incident_omit_pos
#check BGT.Gap.Power.Rotations.Sketch.CutGram.absorb_exp
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.absorb_exp
#check BGT.Gap.Power.Rotations.Sketch.CutGram.close
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.close
#check BGT.Gap.Power.Rotations.Sketch.CutGram.block_entry
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.block_entry
#check BGT.Gap.Power.Rotations.Sketch.CutGram.block_flip
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.block_flip
#check BGT.Gap.Power.Rotations.Sketch.CutGram.both_blocks
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.both_blocks
#check BGT.Gap.Power.Rotations.Sketch.CutGram.cancel_blocks
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.cancel_blocks
#check BGT.Gap.Power.Rotations.Sketch.CutGram.on_block
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.on_block
#check BGT.Gap.Power.Rotations.Sketch.CutGram.gram_amgm
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.gram_amgm
#check BGT.Gap.Power.Rotations.Sketch.CutGram.gram_area
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.gram_area
#check BGT.Gap.Power.Rotations.Sketch.CutGram.mass_le
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.mass_le
#check BGT.Gap.Power.Rotations.Sketch.CutGram.mass_scale
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.mass_scale
#check BGT.Gap.Power.Rotations.Sketch.CutGram.mass_scale_col
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.mass_scale_col
#check BGT.Gap.Power.Rotations.Sketch.CutGram.scale_area
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.scale_area
#check BGT.Gap.Power.Rotations.Sketch.CutGram.reduced_shadow
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.reduced_shadow
#check BGT.Gap.Power.Rotations.Sketch.CutGram.reduced_small
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.reduced_small
#check BGT.Gap.Power.Rotations.Sketch.CutGram.turn_reduced
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.turn_reduced
#check BGT.Gap.Power.Rotations.Sketch.CutGram.area_layout
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.area_layout
#check BGT.Gap.Power.Rotations.Sketch.CutGram.cut_energy
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.cut_energy
#check BGT.Gap.Power.Rotations.Sketch.CutGram.cut_nonneg
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.cut_nonneg
#check BGT.Gap.Power.Rotations.Sketch.CutGram.cut_small
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.cut_small
#check BGT.Gap.Power.Rotations.Sketch.CutGram.mask_abs
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.mask_abs
#check BGT.Gap.Power.Rotations.Sketch.CutGram.table_area
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.table_area
#check BGT.Gap.Power.Rotations.Sketch.CutGram.discard_rank
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.discard_rank
#check BGT.Gap.Power.Rotations.Sketch.CutGram.reduced_motion
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.reduced_motion
#check BGT.Gap.Power.Rotations.Sketch.CutGram.mass_distance
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.mass_distance
#check BGT.Gap.Power.Rotations.Sketch.CutGram.pair_distance
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.pair_distance
#check BGT.Gap.Power.Rotations.Sketch.CutGram.delete_weight
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.delete_weight
#check BGT.Gap.Power.Rotations.Sketch.CutGram.down_const
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.down_const
#check BGT.Gap.Power.Rotations.Sketch.CutGram.down_weight
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.down_weight
#check BGT.Gap.Power.Rotations.Sketch.CutGram.tail_mass
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.tail_mass
#check BGT.Gap.Power.Rotations.Sketch.CutGram.test_coordinate
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.test_coordinate
#check BGT.Gap.Power.Rotations.Sketch.CutGram.dust_high
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.dust_high
#check BGT.Gap.Power.Rotations.Sketch.CutGram.dust_low
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.dust_low
#check BGT.Gap.Power.Rotations.Sketch.CutGram.dust_pos
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.dust_pos
#check BGT.Gap.Power.Rotations.Sketch.CutGram.weight_card
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.weight_card
#check BGT.Gap.Power.Rotations.Sketch.CutGram.weight_dust
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.weight_dust
#check BGT.Gap.Power.Rotations.Sketch.CutGram.ap
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.ap
#check BGT.Gap.Power.Rotations.Sketch.CutGram.area_equiv
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.area_equiv
#check BGT.Gap.Power.Rotations.Sketch.CutGram.area_flip
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.area_flip
#check BGT.Gap.Power.Rotations.Sketch.CutGram.energy_equiv
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.energy_equiv
#check BGT.Gap.Power.Rotations.Sketch.CutGram.ep
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.ep
#check BGT.Gap.Power.Rotations.Sketch.CutGram.mass_equiv
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.mass_equiv
#check BGT.Gap.Power.Rotations.Sketch.CutGram.mass_flip
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.mass_flip
#check BGT.Gap.Power.Rotations.Sketch.CutGram.mp
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.mp
#check BGT.Gap.Power.Rotations.Sketch.CutGram.pair_area
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.pair_area
#check BGT.Gap.Power.Rotations.Sketch.CutGram.entries_energy
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.entries_energy
#check BGT.Gap.Power.Rotations.Sketch.CutGram.entries_focus
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.entries_focus
#check BGT.Gap.Power.Rotations.Sketch.CutGram.entries_sub
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.entries_sub
#check BGT.Gap.Power.Rotations.Sketch.CutGram.entries_sum
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.entries_sum
#check BGT.Gap.Power.Rotations.Sketch.CutGram.masked_entry
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.masked_entry
#check BGT.Gap.Power.Rotations.Sketch.CutGram.clip_fee
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.clip_fee
#check BGT.Gap.Power.Rotations.Sketch.CutGram.cut_neg
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.cut_neg
#check BGT.Gap.Power.Rotations.Sketch.CutGram.marked_sum
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.marked_sum
#check BGT.Gap.Power.Rotations.Sketch.CutGram.weight_dust_le
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.weight_dust_le
#check BGT.Gap.Power.Rotations.Sketch.CutGram.carry
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.carry
#check BGT.Gap.Power.Rotations.Sketch.CutGram.frame_bound
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.frame_bound
#check BGT.Gap.Power.Rotations.Sketch.CutGram.pair_bound
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.pair_bound
#check BGT.Gap.Power.Rotations.Sketch.CutGram.front_layout
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.front_layout
#check BGT.Gap.Power.Rotations.Sketch.CutGram.front_update
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.front_update
#check BGT.Gap.Power.Rotations.Sketch.CutGram.basic_fee
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.basic_fee
#check BGT.Gap.Power.Rotations.Sketch.CutGram.harmonic_fee
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.harmonic_fee
#check BGT.Gap.Power.Rotations.Sketch.CutGram.rule_sharp
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.rule_sharp
#check BGT.Gap.Power.Rotations.Sketch.CutGram.mask_peel
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.mask_peel
#check BGT.Gap.Power.Rotations.Sketch.CutGram.move_table
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.move_table
#check BGT.Gap.Power.Rotations.Sketch.CutGram.peel_update
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.peel_update
#check BGT.Gap.Power.Rotations.Sketch.CutGram.remove_cost
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.remove_cost
#check BGT.Gap.Power.Rotations.Sketch.CutGram.mask_option
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.mask_option
#check BGT.Gap.Power.Rotations.Sketch.CutGram.split_option
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.split_option
#check BGT.Gap.Power.Rotations.Sketch.CutGram.option_sum
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.option_sum
#check BGT.Gap.Power.Rotations.Sketch.CutGram.Ledger.cost
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.Ledger.cost
#check BGT.Gap.Power.Rotations.Sketch.CutGram.Ledger.joint
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.Ledger.joint
#check BGT.Gap.Power.Rotations.Sketch.CutGram.Ledger.positive
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.Ledger.positive
#check BGT.Gap.Power.Rotations.Sketch.CutGram.Ledger.price
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.Ledger.price
#check BGT.Gap.Power.Rotations.Sketch.CutGram.Ledger.reduce
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.Ledger.reduce
#check BGT.Gap.Power.Rotations.Sketch.CutGram.full_line
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.full_line
#check BGT.Gap.Power.Rotations.Sketch.CutGram.scalar_preserves
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.scalar_preserves
#check BGT.Gap.Power.Rotations.Sketch.CutGram.unit_line
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.unit_line
#check BGT.Gap.Power.Rotations.Sketch.CutGram.pay_test
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.pay_test
#check BGT.Gap.Power.Rotations.Sketch.CutGram.test_insertions
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.test_insertions
#check BGT.Gap.Power.Rotations.Sketch.CutGram.erase_small
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.erase_small
#check BGT.Gap.Power.Rotations.Sketch.CutGram.erase_val
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.erase_val
#check BGT.Gap.Power.Rotations.Sketch.CutGram.small_colours
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.small_colours
#check BGT.Gap.Power.Rotations.Sketch.CutGram.split_links
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.split_links
#check BGT.Gap.Power.Rotations.Sketch.CutGram.faces_insert
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.faces_insert
#check BGT.Gap.Power.Rotations.Sketch.CutGram.mark_pos
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.mark_pos
#check BGT.Gap.Power.Rotations.Sketch.CutGram.mark_zero
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.mark_zero
#check BGT.Gap.Power.Rotations.Sketch.CutGram.surplus_pos
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.surplus_pos
#check BGT.Gap.Power.Rotations.Sketch.CutGram.compress_area
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.compress_area
#check BGT.Gap.Power.Rotations.Sketch.CutGram.mirrorL
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.mirrorL
#check BGT.Gap.Power.Rotations.Sketch.CutGram.mirrorR
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.mirrorR
#check BGT.Gap.Power.Rotations.Sketch.CutGram.mirror_energy
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.mirror_energy
#check BGT.Gap.Power.Rotations.Sketch.CutGram.charge_nonneg
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.charge_nonneg
#check BGT.Gap.Power.Rotations.Sketch.CutGram.one_across
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.one_across
#check BGT.Gap.Power.Rotations.Sketch.CutGram.one_within
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.one_within
#check BGT.Gap.Power.Rotations.Sketch.CutGram.clip_cost
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.clip_cost
#check BGT.Gap.Power.Rotations.Sketch.CutGram.colour_cost
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.colour_cost
#check BGT.Gap.Power.Rotations.Sketch.CutGram.gate_bound
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.gate_bound
#check BGT.Gap.Power.Rotations.Sketch.CutGram.parse_energy
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.parse_energy
#check BGT.Gap.Power.Rotations.Sketch.CutGram.synth_energy
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.synth_energy
#check BGT.Gap.Power.Rotations.Sketch.CutGram.scalar_energy
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.scalar_energy
#check BGT.Gap.Power.Rotations.Sketch.CutGram.scalar_motion
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.scalar_motion
#check BGT.Gap.Power.Rotations.Sketch.CutGram.scalar_turn
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.scalar_turn
#check BGT.Gap.Power.Rotations.Sketch.CutGram.option_trace
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.option_trace
#check BGT.Gap.Power.Rotations.Sketch.CutGram.option_update
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.option_update
#check BGT.Gap.Power.Rotations.Sketch.CutGram.scalar_harmonic
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.scalar_harmonic
#check BGT.Gap.Power.Rotations.Sketch.CutGram.output_mass
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.output_mass
#check BGT.Gap.Power.Rotations.Sketch.CutGram.scalar_purity
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.scalar_purity
#check BGT.Gap.Power.Rotations.Sketch.CutGram.split_walsh
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.split_walsh
#check BGT.Gap.Power.Rotations.Sketch.CutGram.Ignores.skip
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.Ignores.skip
#check BGT.Gap.Power.Rotations.Sketch.CutGram.term_cross
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.term_cross
#check BGT.Gap.Power.Rotations.Sketch.CutGram.term_local
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.term_local
#check BGT.Gap.Power.Rotations.Sketch.CutGram.three_updates
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.three_updates
#check BGT.Gap.Power.Rotations.Sketch.CutGram.two_rows
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.two_rows
#check BGT.Gap.Power.Rotations.Sketch.CutGram.down_owed
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.down_owed
#check BGT.Gap.Power.Rotations.Sketch.CutGram.outside_erase
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.outside_erase
#check BGT.Gap.Power.Rotations.Sketch.CutGram.owed_pos
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.owed_pos
#check BGT.Gap.Power.Rotations.Sketch.CutGram.up_owed
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.up_owed
#check BGT.Gap.Power.Rotations.Sketch.CutGram.move_layout
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.move_layout
#check BGT.Gap.Power.Rotations.Sketch.CutGram.clip_area
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.clip_area
#check BGT.Gap.Power.Rotations.Sketch.CutGram.clip_column
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.clip_column
#check BGT.Gap.Power.Rotations.Sketch.CutGram.clip_one
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.clip_one
#check BGT.Gap.Power.Rotations.Sketch.CutGram.duplicate
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.duplicate
#check BGT.Gap.Power.Rotations.Sketch.CutGram.off_diagonal
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.off_diagonal
#check BGT.Gap.Power.Rotations.Sketch.CutGram.term_sum
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.term_sum
#check BGT.Gap.Power.Rotations.Sketch.CutGram.absorb_row
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.absorb_row
#check BGT.Gap.Power.Rotations.Sketch.CutGram.rule
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.rule
#check BGT.Gap.Power.Rotations.Sketch.CutGram.tested_at
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.tested_at
#check BGT.Gap.Power.Rotations.Sketch.CutGram.coeff
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.coeff
#check BGT.Gap.Power.Rotations.Sketch.CutGram.overlap
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.overlap
#check BGT.Gap.Power.Rotations.Sketch.CutGram.shadow_error
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.shadow_error
#check BGT.Gap.Power.Rotations.Sketch.CutGram.shadow_step
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.shadow_step
#check BGT.Gap.Power.Rotations.Sketch.CutGram.cut_shorten
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.cut_shorten
#check BGT.Gap.Power.Rotations.Sketch.CutGram.mask_two
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.mask_two
#check BGT.Gap.Power.Rotations.Sketch.CutGram.two_layout
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.two_layout
#check BGT.Gap.Power.Rotations.Sketch.CutGram.deep_energy
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.deep_energy
#check BGT.Gap.Power.Rotations.Sketch.CutGram.deep_ignores
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.deep_ignores
#check BGT.Gap.Power.Rotations.Sketch.CutGram.insert_coordinates
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.insert_coordinates
#check BGT.Gap.Power.Rotations.Sketch.CutGram.variance_target
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.variance_target
#check BGT.Gap.Power.Rotations.Sketch.CutGram.cross_cost
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.cross_cost
#check BGT.Gap.Power.Rotations.Sketch.CutGram.mass_change
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.mass_change
#check BGT.Gap.Power.Rotations.Sketch.CutGram.thread_energy
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.thread_energy
#check BGT.Gap.Power.Rotations.Sketch.CutGram.ignores_trace
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.ignores_trace
#check BGT.Gap.Power.Rotations.Sketch.CutGram.term_self
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.term_self
#check BGT.Gap.Power.Rotations.Sketch.CutGram.trace_dual
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.trace_dual
#check BGT.Gap.Power.Rotations.Sketch.CutGram.mask_first
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.mask_first
#check BGT.Gap.Power.Rotations.Sketch.CutGram.trim_at
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.trim_at
#check BGT.Gap.Power.Rotations.Sketch.CutGram.trim_entry
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.trim_entry
#check BGT.Gap.Power.Rotations.Sketch.CutGram.trim_insertions
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.trim_insertions
#check BGT.Gap.Power.Rotations.Sketch.CutGram.turn_dot
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.turn_dot
#check BGT.Gap.Power.Rotations.Sketch.CutGram.turn_energy
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.turn_energy
#check BGT.Gap.Power.Rotations.Sketch.CutGram.turn_layout
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.turn_layout
#check BGT.Gap.Power.Rotations.Sketch.CutGram.turn_pair
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.turn_pair
#check BGT.Gap.Power.Rotations.Sketch.CutGram.faces_pos
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.faces_pos
#check BGT.Gap.Power.Rotations.Sketch.CutGram.incident_pos
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.incident_pos
#check BGT.Gap.Power.Rotations.Sketch.CutGram.total_across
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.total_across
#check BGT.Gap.Power.Rotations.Sketch.CutGram.total_within
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.total_within
#check BGT.Gap.Power.Rotations.Sketch.CutGram.center_cost
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.center_cost
#check BGT.Gap.Power.Rotations.Sketch.CutGram.ordinary
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.ordinary
#check BGT.Gap.Power.Rotations.Sketch.CutGram.ordinary_small
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.ordinary_small
#check BGT.Gap.Power.Rotations.Sketch.CutGram.cut_compress
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.cut_compress
#check BGT.Gap.Power.Rotations.Sketch.CutGram.split_update
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.split_update
#check BGT.Gap.Power.Rotations.Sketch.CutGram.vacant_frame
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.vacant_frame
#check BGT.Gap.Power.Rotations.Sketch.CutGram.vector_at
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.vector_at
#check BGT.Gap.Power.Rotations.Sketch.CutGram.vector_motion
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.vector_motion
#check BGT.Gap.Power.Rotations.Sketch.CutGram.vector_size
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.vector_size
#check BGT.Gap.Power.Rotations.Sketch.CutGram.vector_turn
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.vector_turn
#check BGT.Gap.Power.Rotations.Sketch.CutGram.weight_add
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.weight_add
#check BGT.Gap.Power.Rotations.Sketch.CutGram.weight_le
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.weight_le
#check BGT.Gap.Power.Rotations.Sketch.CutGram.weight_mul
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.weight_mul
#check BGT.Gap.Power.Rotations.Sketch.CutGram.weight_omit
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.weight_omit
#check BGT.Gap.Power.Rotations.Sketch.CutGram.weight_pos
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.weight_pos
#check BGT.Gap.Power.Rotations.Sketch.CutGram.weight_sum
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.weight_sum
#check BGT.Gap.Power.Rotations.Sketch.CutGram.weight_surplus
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.weight_surplus
#check BGT.Gap.Power.Rotations.Sketch.CutGram.within
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.within
#check BGT.Gap.Power.Rotations.Sketch.CutGram.within_charge
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.within_charge
#check BGT.Gap.Power.Rotations.Sketch.CutGram.within_energy
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.within_energy
#check BGT.Gap.Power.Rotations.Sketch.CutGram.within_trace
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.within_trace
#check BGT.Gap.Power.Rotations.Sketch.ray_cross_bound
#print axioms BGT.Gap.Power.Rotations.Sketch.ray_cross_bound
#check BGT.Gap.Power.Rotations.Sketch.ray_error
#print axioms BGT.Gap.Power.Rotations.Sketch.ray_error
#check BGT.Gap.Power.Rotations.Sketch.ray_shift_error
#print axioms BGT.Gap.Power.Rotations.Sketch.ray_shift_error
#check BGT.Gap.Power.Rotations.Sketch.ray_bessel
#print axioms BGT.Gap.Power.Rotations.Sketch.ray_bessel
#check BGT.Gap.Power.Rotations.Sketch.ray_sum
#print axioms BGT.Gap.Power.Rotations.Sketch.ray_sum
#check BGT.Gap.Power.Rotations.Sketch.ray_total
#print axioms BGT.Gap.Power.Rotations.Sketch.ray_total
#check BGT.Gap.Power.Rotations.Sketch.ray_unit
#print axioms BGT.Gap.Power.Rotations.Sketch.ray_unit
#check BGT.Gap.Power.Rotations.Sketch.ray_capacity
#print axioms BGT.Gap.Power.Rotations.Sketch.ray_capacity
#check BGT.Gap.Power.Rotations.Sketch.ray_design_error
#print axioms BGT.Gap.Power.Rotations.Sketch.ray_design_error
#check BGT.Gap.Power.Rotations.Sketch.ray_middle
#print axioms BGT.Gap.Power.Rotations.Sketch.ray_middle
#check BGT.Gap.Power.Rotations.Sketch.ray_ratio
#print axioms BGT.Gap.Power.Rotations.Sketch.ray_ratio
#check BGT.Gap.Power.Rotations.Sketch.ray_compare
#print axioms BGT.Gap.Power.Rotations.Sketch.ray_compare
#check BGT.Gap.Power.Rotations.Sketch.ray_flip_inner
#print axioms BGT.Gap.Power.Rotations.Sketch.ray_flip_inner
#check BGT.Gap.Power.Rotations.Sketch.ray_flip_test
#print axioms BGT.Gap.Power.Rotations.Sketch.ray_flip_test
#check BGT.Gap.Power.Rotations.Sketch.ray_square_sum
#print axioms BGT.Gap.Power.Rotations.Sketch.ray_square_sum
#check BGT.Gap.Power.Rotations.Sketch.ray_frame_adjoint
#print axioms BGT.Gap.Power.Rotations.Sketch.ray_frame_adjoint
#check BGT.Gap.Power.Rotations.Sketch.ray_frame_cut
#print axioms BGT.Gap.Power.Rotations.Sketch.ray_frame_cut
#check BGT.Gap.Power.Rotations.Sketch.ray_input
#print axioms BGT.Gap.Power.Rotations.Sketch.ray_input
#check BGT.Gap.Power.Rotations.Sketch.ray_operator
#print axioms BGT.Gap.Power.Rotations.Sketch.ray_operator
#check BGT.Gap.Power.Rotations.Sketch.ray_start_cost
#print axioms BGT.Gap.Power.Rotations.Sketch.ray_start_cost
#check BGT.Gap.Power.Rotations.Sketch.ray_flat
#print axioms BGT.Gap.Power.Rotations.Sketch.ray_flat
#check BGT.Gap.Power.Rotations.Sketch.rayMean_image
#print axioms BGT.Gap.Power.Rotations.Sketch.rayMean_image
#check BGT.Gap.Power.Rotations.Sketch.rayMean_small
#print axioms BGT.Gap.Power.Rotations.Sketch.rayMean_small
#check BGT.Gap.Power.Rotations.Sketch.ray_dot_split
#print axioms BGT.Gap.Power.Rotations.Sketch.ray_dot_split
#check BGT.Gap.Power.Rotations.Sketch.ray_frame_left
#print axioms BGT.Gap.Power.Rotations.Sketch.ray_frame_left
#check BGT.Gap.Power.Rotations.Sketch.ray_frame_right
#print axioms BGT.Gap.Power.Rotations.Sketch.ray_frame_right
#check BGT.Gap.Power.Rotations.Sketch.ray_project
#print axioms BGT.Gap.Power.Rotations.Sketch.ray_project
#check BGT.Gap.Power.Rotations.Sketch.ray_score_cost
#print axioms BGT.Gap.Power.Rotations.Sketch.ray_score_cost
#check BGT.Gap.Power.Rotations.Sketch.ray_score_le
#print axioms BGT.Gap.Power.Rotations.Sketch.ray_score_le
#check BGT.Gap.Power.Rotations.Sketch.ray_score_split
#print axioms BGT.Gap.Power.Rotations.Sketch.ray_score_split
#check BGT.Gap.Power.Rotations.Sketch.ray_slack
#print axioms BGT.Gap.Power.Rotations.Sketch.ray_slack
#check BGT.Gap.Power.Rotations.Sketch.ray_cross
#print axioms BGT.Gap.Power.Rotations.Sketch.ray_cross
#check BGT.Gap.Power.Rotations.Sketch.ray_dot
#print axioms BGT.Gap.Power.Rotations.Sketch.ray_dot
#check BGT.Gap.Power.Rotations.Sketch.ray_mean_id
#print axioms BGT.Gap.Power.Rotations.Sketch.ray_mean_id
#check BGT.Gap.Power.Rotations.Sketch.ray_test_mean
#print axioms BGT.Gap.Power.Rotations.Sketch.ray_test_mean
#check BGT.Gap.Power.Rotations.Sketch.screened_cov
#print axioms BGT.Gap.Power.Rotations.Sketch.screened_cov
#check BGT.Gap.Power.Rotations.Sketch.screened_quad
#print axioms BGT.Gap.Power.Rotations.Sketch.screened_quad
#check BGT.Gap.Power.Rotations.Sketch.screened_variance
#print axioms BGT.Gap.Power.Rotations.Sketch.screened_variance
#check BGT.Gap.Power.Rotations.Sketch.Sampling.stair_amplify
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.stair_amplify
#check BGT.Gap.Power.Rotations.Sketch.Sampling.stair_le
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.stair_le
#check BGT.Gap.Power.Rotations.Sketch.Sampling.stair_length
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.stair_length
#check BGT.Gap.Power.Rotations.Sketch.Sampling.stair_terminal
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.stair_terminal
#check BGT.Gap.Power.Rotations.Sketch.Sampling.stair_letters
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.stair_letters
#check BGT.Gap.Power.Rotations.Sketch.Sampling.short_amplify
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.short_amplify
#check BGT.Gap.Power.Rotations.Sketch.Sampling.mixes_relax
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.mixes_relax
#check BGT.Gap.Power.Rotations.Sketch.Sampling.stair_shell
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.stair_shell
#check BGT.Gap.Power.Rotations.Sketch.twice_budget
#print axioms BGT.Gap.Power.Rotations.Sketch.twice_budget
#check BGT.Gap.Power.Rotations.Sketch.twice_price
#print axioms BGT.Gap.Power.Rotations.Sketch.twice_price
#check BGT.Gap.Power.Rotations.Sketch.twice_room
#print axioms BGT.Gap.Power.Rotations.Sketch.twice_room
#check BGT.Gap.Power.Rotations.Sketch.TwiceSpread.final_projection
#print axioms BGT.Gap.Power.Rotations.Sketch.TwiceSpread.final_projection
#check BGT.Gap.Power.Rotations.Sketch.twice_restore
#print axioms BGT.Gap.Power.Rotations.Sketch.twice_restore
#check BGT.Gap.Power.Rotations.Sketch.assembly_twice
#print axioms BGT.Gap.Power.Rotations.Sketch.assembly_twice
#check BGT.Gap.Power.Rotations.Sketch.twice_return
#print axioms BGT.Gap.Power.Rotations.Sketch.twice_return
#check BGT.Gap.Power.Rotations.Sketch.TwiceSpread.initial
#print axioms BGT.Gap.Power.Rotations.Sketch.TwiceSpread.initial
#check BGT.Gap.Power.Rotations.Sketch.TwiceSpread.low_rank
#print axioms BGT.Gap.Power.Rotations.Sketch.TwiceSpread.low_rank
#check BGT.Gap.Power.Rotations.Sketch.TwiceSpread.pair
#print axioms BGT.Gap.Power.Rotations.Sketch.TwiceSpread.pair
#check BGT.Gap.Power.Rotations.Sketch.cut_inner
#print axioms BGT.Gap.Power.Rotations.Sketch.cut_inner
#check BGT.Gap.Power.Rotations.Sketch.walsh_cell
#print axioms BGT.Gap.Power.Rotations.Sketch.walsh_cell
#check BGT.Gap.Power.Rotations.Sketch.walsh_card
#print axioms BGT.Gap.Power.Rotations.Sketch.walsh_card
#check BGT.Gap.Power.Rotations.Sketch.walsh_cost
#print axioms BGT.Gap.Power.Rotations.Sketch.walsh_cost
#check BGT.Gap.Power.Rotations.Sketch.tagged_probe_change
#print axioms BGT.Gap.Power.Rotations.Sketch.tagged_probe_change
#check BGT.Gap.Power.Rotations.Sketch.tagged_entry
#print axioms BGT.Gap.Power.Rotations.Sketch.tagged_entry
#check BGT.Gap.Power.Rotations.Sketch.tagged_gram
#print axioms BGT.Gap.Power.Rotations.Sketch.tagged_gram
#check BGT.Gap.Power.Rotations.Sketch.tagged_sign
#print axioms BGT.Gap.Power.Rotations.Sketch.tagged_sign
#check BGT.Gap.Power.Rotations.Sketch.mean_tagged
#print axioms BGT.Gap.Power.Rotations.Sketch.mean_tagged
#check BGT.Gap.Power.Rotations.Sketch.mean_tagged_weight
#print axioms BGT.Gap.Power.Rotations.Sketch.mean_tagged_weight
#check BGT.Gap.Power.Rotations.Sketch.tagged_cov
#print axioms BGT.Gap.Power.Rotations.Sketch.tagged_cov
#check BGT.Gap.Power.Rotations.Sketch.walsh_pad_bound
#print axioms BGT.Gap.Power.Rotations.Sketch.walsh_pad_bound
#check BGT.Gap.Power.Rotations.Sketch.walsh_pad_mean
#print axioms BGT.Gap.Power.Rotations.Sketch.walsh_pad_mean
#check BGT.Gap.Power.Rotations.Sketch.walsh_pad_total
#print axioms BGT.Gap.Power.Rotations.Sketch.walsh_pad_total
#check BGT.Gap.Power.Rotations.Sketch.tagged_price
#print axioms BGT.Gap.Power.Rotations.Sketch.tagged_price
#check BGT.Gap.Power.Rotations.Sketch.common_tag
#print axioms BGT.Gap.Power.Rotations.Sketch.common_tag
#check BGT.Gap.Power.Rotations.Sketch.good_probe_norm
#print axioms BGT.Gap.Power.Rotations.Sketch.good_probe_norm
#check BGT.Gap.Power.Rotations.Sketch.probe_split
#print axioms BGT.Gap.Power.Rotations.Sketch.probe_split
#check BGT.Gap.Power.Rotations.Sketch.walsh_abs
#print axioms BGT.Gap.Power.Rotations.Sketch.walsh_abs
#check BGT.Gap.Power.Rotations.Sketch.walsh_bit
#print axioms BGT.Gap.Power.Rotations.Sketch.walsh_bit
#check BGT.Gap.Power.Rotations.Sketch.walsh_mean
#print axioms BGT.Gap.Power.Rotations.Sketch.walsh_mean
#check BGT.Gap.Power.Rotations.Sketch.bits_fit
#print axioms BGT.Gap.Power.Rotations.Sketch.bits_fit
#check BGT.Gap.Power.Rotations.Sketch.bits_small
#print axioms BGT.Gap.Power.Rotations.Sketch.bits_small
#check BGT.Gap.Power.Rotations.Sketch.some_tag
#print axioms BGT.Gap.Power.Rotations.Sketch.some_tag
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.large_factor
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.large_factor
#check BGT.Gap.Power.Rotations.Sketch.CutGram.steady_sum
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.steady_sum
#check BGT.Gap.Power.Rotations.Sketch.CutGram.Ledger.steady
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.Ledger.steady
#check BGT.Gap.Power.Rotations.Sketch.CutGram.mask_trace
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.mask_trace
#check BGT.Gap.Power.Rotations.Sketch.CutGram.masked_fee
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.masked_fee
#check BGT.Gap.Power.Rotations.Sketch.CutGram.substitute_fee
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.substitute_fee
#check BGT.Gap.Power.Rotations.Sketch.CutGram.gate_flat
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.gate_flat
#check BGT.Gap.Power.Rotations.Sketch.CutGram.gate_raw
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.gate_raw
#check BGT.Gap.Power.Rotations.Sketch.CutGram.empty_cost
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.empty_cost
#check BGT.Gap.Power.Rotations.Sketch.CutGram.tier_ranges
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.tier_ranges
#check BGT.Gap.Power.Rotations.Sketch.CutGram.tier_room
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.tier_room
#check BGT.Gap.Power.Rotations.Sketch.tier_drop
#print axioms BGT.Gap.Power.Rotations.Sketch.tier_drop
#check BGT.Gap.Power.Rotations.Sketch.tier_fit
#print axioms BGT.Gap.Power.Rotations.Sketch.tier_fit
#check BGT.Gap.Power.Rotations.Sketch.tier_protected
#print axioms BGT.Gap.Power.Rotations.Sketch.tier_protected
#check BGT.Gap.Power.Rotations.Sketch.tier_flat
#print axioms BGT.Gap.Power.Rotations.Sketch.tier_flat
#check BGT.Gap.Power.Rotations.Sketch.CutGram.tier_lists
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.tier_lists
#check BGT.Gap.Power.Rotations.Sketch.CutGram.tier_purity
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.tier_purity
#check BGT.Gap.Power.Rotations.Sketch.CutGram.tier_ledger
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.tier_ledger
#check BGT.Gap.Power.Rotations.Sketch.CutGram.tier_pay
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.tier_pay
#check BGT.Gap.Power.Rotations.Sketch.CutGram.tier_removal
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.tier_removal
#check BGT.Gap.Power.Rotations.Sketch.tier_repeat
#print axioms BGT.Gap.Power.Rotations.Sketch.tier_repeat
#check BGT.Gap.Power.Rotations.Sketch.tier_return
#print axioms BGT.Gap.Power.Rotations.Sketch.tier_return
#check BGT.Gap.Power.Rotations.Sketch.CutGram.tier_ceiling
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.tier_ceiling
#check BGT.Gap.Power.Rotations.Sketch.CutGram.tier_cross
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.tier_cross
#check BGT.Gap.Power.Rotations.Sketch.CutGram.tier_harmonic
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.tier_harmonic
#check BGT.Gap.Power.Rotations.Sketch.CutGram.tier_pair
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.tier_pair
#check BGT.Gap.Power.Rotations.Sketch.CutGram.tier_space
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.tier_space
#check BGT.Gap.Power.Rotations.Sketch.tier_step
#print axioms BGT.Gap.Power.Rotations.Sketch.tier_step
#check BGT.Gap.Power.Rotations.Sketch.CutGram.tier_dust
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.tier_dust
#check BGT.Gap.Power.Rotations.Sketch.CutGram.tier_tail
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.tier_tail
#check BGT.Gap.Power.Rotations.Sketch.CutGram.tier_pad
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.tier_pad
#check BGT.Gap.Power.Rotations.Sketch.CutGram.tier_tests
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.tier_tests
#check BGT.Gap.Power.Rotations.Sketch.CutGram.tier_variance
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.tier_variance
#check BGT.Gap.Power.Rotations.Shadows.pullback
#print axioms BGT.Gap.Power.Rotations.Shadows.pullback
#check BGT.Gap.Power.Rotations.Tracks.lift_relative
#print axioms BGT.Gap.Power.Rotations.Tracks.lift_relative
#check BGT.Gap.Power.Rotations.SecondBlock.ready
#print axioms BGT.Gap.Power.Rotations.SecondBlock.ready
#check BGT.Gap.Power.Rotations.pack_ready
#print axioms BGT.Gap.Power.Rotations.pack_ready
#check BGT.Gap.Power.Rotations.marginal_inner
#print axioms BGT.Gap.Power.Rotations.marginal_inner
#check BGT.Gap.Power.Rotations.marginal_move
#print axioms BGT.Gap.Power.Rotations.marginal_move
#check BGT.Gap.Power.Rotations.marginal_norm
#print axioms BGT.Gap.Power.Rotations.marginal_norm
#check BGT.Gap.Power.Rotations.marginal_sq
#print axioms BGT.Gap.Power.Rotations.marginal_sq
#check BGT.Gap.Power.Rotations.mat_action
#print axioms BGT.Gap.Power.Rotations.mat_action
#check BGT.Gap.Power.Rotations.mat_slice
#print axioms BGT.Gap.Power.Rotations.mat_slice
#check BGT.Gap.Power.Rotations.mat_swap
#print axioms BGT.Gap.Power.Rotations.mat_swap
#check BGT.Gap.Power.Rotations.rectangular_gram
#print axioms BGT.Gap.Power.Rotations.rectangular_gram
#check BGT.Gap.Power.Rotations.Sketch.energy_one
#print axioms BGT.Gap.Power.Rotations.Sketch.energy_one
#check BGT.Gap.Power.Rotations.Sketch.energy_sum
#print axioms BGT.Gap.Power.Rotations.Sketch.energy_sum
#check BGT.Gap.Power.Rotations.Sketch.energy_zero
#print axioms BGT.Gap.Power.Rotations.Sketch.energy_zero
#check BGT.Gap.Power.Rotations.Sketch.proj_inner
#print axioms BGT.Gap.Power.Rotations.Sketch.proj_inner
#check BGT.Gap.Power.Rotations.Sketch.unit_basis
#print axioms BGT.Gap.Power.Rotations.Sketch.unit_basis
#check BGT.Gap.Power.Rotations.Sketch.BlockScale.remaining
#print axioms BGT.Gap.Power.Rotations.Sketch.BlockScale.remaining
#check BGT.Gap.Power.Rotations.Sketch.BlockScale.split_eq
#print axioms BGT.Gap.Power.Rotations.Sketch.BlockScale.split_eq
#check BGT.Gap.Power.Rotations.Sketch.Sampling.StepMix.drift
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.StepMix.drift
#check BGT.Gap.Power.Rotations.Sketch.Sampling.StepMix.noise
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.StepMix.noise
#check BGT.Gap.Power.Rotations.Sketch.Sampling.StepMix.localError
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.StepMix.localError
#check BGT.Gap.Power.Rotations.Sketch.Sampling.Feasible.expand
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.Feasible.expand
#check BGT.Gap.Power.Rotations.Sketch.Sampling.amplify_on
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.amplify_on
#check BGT.Gap.Power.Rotations.Sketch.tilt_sharp
#print axioms BGT.Gap.Power.Rotations.Sketch.tilt_sharp
#check BGT.Gap.Power.Rotations.Sketch.opening_mesh_fit
#print axioms BGT.Gap.Power.Rotations.Sketch.opening_mesh_fit
#check BGT.Gap.Power.Rotations.Sketch.Design.arc_not_early
#print axioms BGT.Gap.Power.Rotations.Sketch.Design.arc_not_early
#check BGT.Gap.Power.Rotations.Sketch.Design.arc_gap_window
#print axioms BGT.Gap.Power.Rotations.Sketch.Design.arc_gap_window
#check BGT.Gap.Power.Rotations.Sketch.Ready.arc_gap_count
#print axioms BGT.Gap.Power.Rotations.Sketch.Ready.arc_gap_count
#check BGT.Gap.Power.Rotations.Sketch.Ready.arc_generic_count
#print axioms BGT.Gap.Power.Rotations.Sketch.Ready.arc_generic_count
#check BGT.Gap.Power.Rotations.Sketch.first_mixed
#print axioms BGT.Gap.Power.Rotations.Sketch.first_mixed
#check BGT.Gap.Power.Rotations.Sketch.mixedMass_comm
#print axioms BGT.Gap.Power.Rotations.Sketch.mixedMass_comm
#check BGT.Gap.Power.Rotations.Sketch.mixedMass_self
#print axioms BGT.Gap.Power.Rotations.Sketch.mixedMass_self
#check BGT.Gap.Power.Rotations.Sketch.mixedMass_split
#print axioms BGT.Gap.Power.Rotations.Sketch.mixedMass_split
#check BGT.Gap.Power.Rotations.Sketch.mixedRows_basis
#print axioms BGT.Gap.Power.Rotations.Sketch.mixedRows_basis
#check BGT.Gap.Power.Rotations.Sketch.purity_split
#print axioms BGT.Gap.Power.Rotations.Sketch.purity_split
#check BGT.Gap.Power.Rotations.Sketch.Disc.maximal_energy
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.maximal_energy
#check BGT.Gap.Power.Rotations.Sketch.Disc.radial_energy
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.radial_energy
#check BGT.Gap.Power.Rotations.Sketch.CutGram.average_bulk
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.average_bulk
#check BGT.Gap.Power.Rotations.Sketch.CutGram.sharp_rule
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.sharp_rule
#check BGT.Gap.Power.Rotations.Sketch.Design.arc_gap_ascent
#print axioms BGT.Gap.Power.Rotations.Sketch.Design.arc_gap_ascent
#check BGT.Gap.Power.Rotations.Sketch.arc_ascent
#print axioms BGT.Gap.Power.Rotations.Sketch.arc_ascent
#check BGT.Gap.Power.Rotations.Sketch.motion_conjugate
#print axioms BGT.Gap.Power.Rotations.Sketch.motion_conjugate
#check BGT.Gap.Power.Rotations.Sketch.motion_flat
#print axioms BGT.Gap.Power.Rotations.Sketch.motion_flat
#check BGT.Gap.Power.Rotations.Sketch.turn_power
#print axioms BGT.Gap.Power.Rotations.Sketch.turn_power
#check BGT.Gap.Power.Rotations.Sketch.arc_bucket
#print axioms BGT.Gap.Power.Rotations.Sketch.arc_bucket
#check BGT.Gap.Power.Rotations.Sketch.ArcScale.control
#print axioms BGT.Gap.Power.Rotations.Sketch.ArcScale.control
#check BGT.Gap.Power.Rotations.Sketch.arc_fee
#print axioms BGT.Gap.Power.Rotations.Sketch.arc_fee
#check BGT.Gap.Power.Rotations.Sketch.arc_fit
#print axioms BGT.Gap.Power.Rotations.Sketch.arc_fit
#check BGT.Gap.Power.Rotations.Sketch.Ready.mesh_count
#print axioms BGT.Gap.Power.Rotations.Sketch.Ready.mesh_count
#check BGT.Gap.Power.Rotations.Sketch.ArcControl.clique
#print axioms BGT.Gap.Power.Rotations.Sketch.ArcControl.clique
#check BGT.Gap.Power.Rotations.Sketch.ArcControl.labels
#print axioms BGT.Gap.Power.Rotations.Sketch.ArcControl.labels
#check BGT.Gap.Power.Rotations.Sketch.Mesh.apart
#print axioms BGT.Gap.Power.Rotations.Sketch.Mesh.apart
#check BGT.Gap.Power.Rotations.Sketch.Mesh.assign
#print axioms BGT.Gap.Power.Rotations.Sketch.Mesh.assign
#check BGT.Gap.Power.Rotations.Sketch.Mesh.nonempty
#print axioms BGT.Gap.Power.Rotations.Sketch.Mesh.nonempty
#check BGT.Gap.Power.Rotations.Sketch.mesh_exists
#print axioms BGT.Gap.Power.Rotations.Sketch.mesh_exists
#check BGT.Gap.Power.Rotations.Sketch.Design.arc_net
#print axioms BGT.Gap.Power.Rotations.Sketch.Design.arc_net
#check BGT.Gap.Power.Rotations.Sketch.ArcControl.orbit
#print axioms BGT.Gap.Power.Rotations.Sketch.ArcControl.orbit
#check BGT.Gap.Power.Rotations.Sketch.arc_finish
#print axioms BGT.Gap.Power.Rotations.Sketch.arc_finish
#check BGT.Gap.Power.Rotations.Sketch.arc_path
#print axioms BGT.Gap.Power.Rotations.Sketch.arc_path
#check BGT.Gap.Power.Rotations.Sketch.arc_seed
#print axioms BGT.Gap.Power.Rotations.Sketch.arc_seed
#check BGT.Gap.Power.Rotations.Sketch.arc_start
#print axioms BGT.Gap.Power.Rotations.Sketch.arc_start
#check BGT.Gap.Power.Rotations.Sketch.ArcControl.powers
#print axioms BGT.Gap.Power.Rotations.Sketch.ArcControl.powers
#check BGT.Gap.Power.Rotations.Sketch.CoreBudget.long
#print axioms BGT.Gap.Power.Rotations.Sketch.CoreBudget.long
#check BGT.Gap.Power.Rotations.Sketch.phase_word
#print axioms BGT.Gap.Power.Rotations.Sketch.phase_word
#check BGT.Gap.Power.Rotations.Sketch.arc_design_small
#print axioms BGT.Gap.Power.Rotations.Sketch.arc_design_small
#check BGT.Gap.Power.Rotations.Sketch.arc_precision
#print axioms BGT.Gap.Power.Rotations.Sketch.arc_precision
#check BGT.Gap.Power.Rotations.Sketch.arc_price
#print axioms BGT.Gap.Power.Rotations.Sketch.arc_price
#check BGT.Gap.Power.Rotations.Sketch.Mesh.refine
#print axioms BGT.Gap.Power.Rotations.Sketch.Mesh.refine
#check BGT.Gap.Power.Rotations.Sketch.Mesh.thin
#print axioms BGT.Gap.Power.Rotations.Sketch.Mesh.thin
#check BGT.Gap.Power.Rotations.Sketch.label_reps
#print axioms BGT.Gap.Power.Rotations.Sketch.label_reps
#check BGT.Gap.Power.Rotations.Sketch.paired_reps
#print axioms BGT.Gap.Power.Rotations.Sketch.paired_reps
#check BGT.Gap.Power.Rotations.Sketch.arc_restart
#print axioms BGT.Gap.Power.Rotations.Sketch.arc_restart
#check BGT.Gap.Power.Rotations.Sketch.ArcOrbit.round
#print axioms BGT.Gap.Power.Rotations.Sketch.ArcOrbit.round
#check BGT.Gap.Power.Rotations.Sketch.arc_fine
#print axioms BGT.Gap.Power.Rotations.Sketch.arc_fine
#check BGT.Gap.Power.Rotations.Sketch.Ready.arc_access
#print axioms BGT.Gap.Power.Rotations.Sketch.Ready.arc_access
#check BGT.Gap.Power.Rotations.Sketch.arc_slack
#print axioms BGT.Gap.Power.Rotations.Sketch.arc_slack
#check BGT.Gap.Power.Rotations.Sketch.Design.arc_step
#print axioms BGT.Gap.Power.Rotations.Sketch.Design.arc_step
#check BGT.Gap.Power.Rotations.Sketch.arc_ray_norm
#print axioms BGT.Gap.Power.Rotations.Sketch.arc_ray_norm
#check BGT.Gap.Power.Rotations.Sketch.arc_round
#print axioms BGT.Gap.Power.Rotations.Sketch.arc_round
#check BGT.Gap.Power.Rotations.Sketch.arc_shifted
#print axioms BGT.Gap.Power.Rotations.Sketch.arc_shifted
#check BGT.Gap.Power.Rotations.Sketch.Design.arc_window
#print axioms BGT.Gap.Power.Rotations.Sketch.Design.arc_window
#check BGT.Gap.Power.Rotations.Sketch.arc_diff
#print axioms BGT.Gap.Power.Rotations.Sketch.arc_diff
#check BGT.Gap.Power.Rotations.Sketch.arc_include
#print axioms BGT.Gap.Power.Rotations.Sketch.arc_include
#check BGT.Gap.Power.Rotations.Sketch.arc_power_twist
#print axioms BGT.Gap.Power.Rotations.Sketch.arc_power_twist
#check BGT.Gap.Power.Rotations.Sketch.arc_twist
#print axioms BGT.Gap.Power.Rotations.Sketch.arc_twist
#check BGT.Gap.Power.Rotations.Sketch.core_contraction
#print axioms BGT.Gap.Power.Rotations.Sketch.core_contraction
#check BGT.Gap.Power.Rotations.Tracks.square_price
#print axioms BGT.Gap.Power.Rotations.Tracks.square_price
#check BGT.Gap.Power.Rotations.corner_cost
#print axioms BGT.Gap.Power.Rotations.corner_cost
#check BGT.Gap.Power.Rotations.Sketch.Disc.alt_power_series
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.alt_power_series
#check BGT.Gap.Power.Rotations.Sketch.Disc.arc_cost
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.arc_cost
#check BGT.Gap.Power.Rotations.Sketch.Disc.pure_power
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.pure_power
#check BGT.Gap.Power.Rotations.Sketch.Disc.left_arc
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.left_arc
#check BGT.Gap.Power.Rotations.Sketch.Disc.regular_arc
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.regular_arc
#check BGT.Gap.Power.Rotations.Sketch.Disc.right_arc
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.right_arc
#check BGT.Gap.Power.Rotations.Sketch.Disc.coord_energy
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.coord_energy
#check BGT.Gap.Power.Rotations.Sketch.Disc.rect_decomp
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.rect_decomp
#check BGT.Gap.Power.Rotations.Sketch.Disc.vector_energy
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.vector_energy
#check BGT.Gap.Power.Rotations.Sketch.Disc.choose_arc
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.choose_arc
#check BGT.Gap.Power.Rotations.Sketch.Disc.chosen_bound
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.chosen_bound
#check BGT.Gap.Power.Rotations.Sketch.Disc.dual_eq
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.dual_eq
#check BGT.Gap.Power.Rotations.Sketch.Disc.dual_norm
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.dual_norm
#check BGT.Gap.Power.Rotations.Sketch.Disc.unit_choice
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.unit_choice
#check BGT.Gap.Power.Rotations.Sketch.Disc.sweep_both
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.sweep_both
#check BGT.Gap.Power.Rotations.Sketch.Disc.bilinear_norm
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.bilinear_norm
#check BGT.Gap.Power.Rotations.Sketch.Disc.coeff_rate
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.coeff_rate
#check BGT.Gap.Power.Rotations.Sketch.Disc.coeff_rect
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.coeff_rect
#check BGT.Gap.Power.Rotations.Sketch.Disc.rect_bound
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.rect_bound
#check BGT.Gap.Power.Rotations.Sketch.Disc.SweepBound.mono
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.SweepBound.mono
#check BGT.Gap.Power.Rotations.Sketch.Disc.coeff_poly
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.coeff_poly
#check BGT.Gap.Power.Rotations.Sketch.Disc.coeff_unit
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.coeff_unit
#check BGT.Gap.Power.Rotations.Sketch.Disc.radial_norm
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.radial_norm
#check BGT.Gap.Power.Rotations.Sketch.Disc.step_bound
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.step_bound
#check BGT.Gap.Power.Rotations.Sketch.Disc.SweepBound.next
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.SweepBound.next
#check BGT.Gap.Power.Rotations.Sketch.Disc.double_cost
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.double_cost
#check BGT.Gap.Power.Rotations.Sketch.Disc.down_double
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.down_double
#check BGT.Gap.Power.Rotations.Sketch.Disc.down_succ
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.down_succ
#check BGT.Gap.Power.Rotations.Sketch.Disc.real_append
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.real_append
#check BGT.Gap.Power.Rotations.Sketch.Disc.rect_diff
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.rect_diff
#check BGT.Gap.Power.Rotations.Sketch.Disc.up_double
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.up_double
#check BGT.Gap.Power.Rotations.Sketch.Disc.up_succ
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.up_succ
#check BGT.Gap.Power.Rotations.Sketch.Disc.thin_dual
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.thin_dual
#check BGT.Gap.Power.Rotations.Sketch.Disc.trace_rate
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.trace_rate
#check BGT.Gap.Power.Rotations.splitSize_hi
#print axioms BGT.Gap.Power.Rotations.splitSize_hi
#check BGT.Gap.Power.Rotations.splitSize_lo
#print axioms BGT.Gap.Power.Rotations.splitSize_lo
#check BGT.Gap.Power.Rotations.split_power
#print axioms BGT.Gap.Power.Rotations.split_power
#check BGT.Gap.Power.Rotations.split_room
#print axioms BGT.Gap.Power.Rotations.split_room
#check BGT.Gap.Power.Rotations.stageCount_range
#print axioms BGT.Gap.Power.Rotations.stageCount_range
#check BGT.Gap.Power.Rotations.stage_total
#print axioms BGT.Gap.Power.Rotations.stage_total
#check BGT.Gap.Power.Rotations.outer_width
#print axioms BGT.Gap.Power.Rotations.outer_width
#check BGT.Gap.Power.Rotations.width_quarter
#print axioms BGT.Gap.Power.Rotations.width_quarter
#check BGT.Gap.Power.Rotations.Sketch.kernel_action
#print axioms BGT.Gap.Power.Rotations.Sketch.kernel_action
#check BGT.Gap.Power.Rotations.Sketch.kernel_restrict
#print axioms BGT.Gap.Power.Rotations.Sketch.kernel_restrict
#check BGT.Gap.Power.Rotations.Sketch.CoreAccess.stable
#print axioms BGT.Gap.Power.Rotations.Sketch.CoreAccess.stable
#check BGT.Gap.Power.Rotations.Sketch.ArcControl.near
#print axioms BGT.Gap.Power.Rotations.Sketch.ArcControl.near
#check BGT.Gap.Power.Rotations.Sketch.ArcControl.nonneg
#print axioms BGT.Gap.Power.Rotations.Sketch.ArcControl.nonneg
#check BGT.Gap.Power.Rotations.Sketch.ArcControl.phase
#print axioms BGT.Gap.Power.Rotations.Sketch.ArcControl.phase
#check BGT.Gap.Power.Rotations.Sketch.ArcControl.stable
#print axioms BGT.Gap.Power.Rotations.Sketch.ArcControl.stable
#check BGT.Gap.Power.Rotations.Sketch.kernel_diff
#print axioms BGT.Gap.Power.Rotations.Sketch.kernel_diff
#check BGT.Gap.Power.Rotations.Sketch.kernel_flip
#print axioms BGT.Gap.Power.Rotations.Sketch.kernel_flip
#check BGT.Gap.Power.Rotations.Sketch.frame_half_change
#print axioms BGT.Gap.Power.Rotations.Sketch.frame_half_change
#check BGT.Gap.Power.Rotations.Sketch.kernel_loss
#print axioms BGT.Gap.Power.Rotations.Sketch.kernel_loss
#check BGT.Gap.Power.Rotations.Sketch.unit_half_change
#print axioms BGT.Gap.Power.Rotations.Sketch.unit_half_change
#check BGT.Gap.Power.Rotations.Sketch.NearOn.frame_close
#print axioms BGT.Gap.Power.Rotations.Sketch.NearOn.frame_close
#check BGT.Gap.Power.Rotations.Sketch.NearOn.pull
#print axioms BGT.Gap.Power.Rotations.Sketch.NearOn.pull
#check BGT.Gap.Power.Rotations.Sketch.close_high
#print axioms BGT.Gap.Power.Rotations.Sketch.close_high
#check BGT.Gap.Power.Rotations.Sketch.shift_entry
#print axioms BGT.Gap.Power.Rotations.Sketch.shift_entry
#check BGT.Gap.Power.Rotations.Sketch.shift_kernel
#print axioms BGT.Gap.Power.Rotations.Sketch.shift_kernel
#check BGT.Gap.Power.Rotations.Sketch.ArcControl.uniform
#print axioms BGT.Gap.Power.Rotations.Sketch.ArcControl.uniform
#check BGT.Gap.Power.Rotations.Sketch.kernel_twist
#print axioms BGT.Gap.Power.Rotations.Sketch.kernel_twist
#check BGT.Gap.Power.Rotations.Sketch.ScalarCells.pair_cell
#print axioms BGT.Gap.Power.Rotations.Sketch.ScalarCells.pair_cell
#check BGT.Gap.Power.Rotations.Sketch.paired_rebase
#print axioms BGT.Gap.Power.Rotations.Sketch.paired_rebase
#check BGT.Gap.Power.Rotations.Sketch.Ready.pair_rows
#print axioms BGT.Gap.Power.Rotations.Sketch.Ready.pair_rows
#check BGT.Gap.Power.Rotations.Sketch.mass_lists
#print axioms BGT.Gap.Power.Rotations.Sketch.mass_lists
#check BGT.Gap.Power.Rotations.Sketch.reframe_rows
#print axioms BGT.Gap.Power.Rotations.Sketch.reframe_rows
#check BGT.Gap.Power.Rotations.Sketch.row_sq
#print axioms BGT.Gap.Power.Rotations.Sketch.row_sq
#check BGT.Gap.Power.Rotations.Sketch.sum_rows
#print axioms BGT.Gap.Power.Rotations.Sketch.sum_rows
#check BGT.Gap.Power.Rotations.Sketch.Ready.pair_mass
#print axioms BGT.Gap.Power.Rotations.Sketch.Ready.pair_mass
#check BGT.Gap.Power.Rotations.Sketch.mass_capture
#print axioms BGT.Gap.Power.Rotations.Sketch.mass_capture
#check BGT.Gap.Power.Rotations.Sketch.mass_dim
#print axioms BGT.Gap.Power.Rotations.Sketch.mass_dim
#check BGT.Gap.Power.Rotations.Sketch.mass_fit
#print axioms BGT.Gap.Power.Rotations.Sketch.mass_fit
#check BGT.Gap.Power.Rotations.Sketch.mass_peel
#print axioms BGT.Gap.Power.Rotations.Sketch.mass_peel
#check BGT.Gap.Power.Rotations.Sketch.mass_record
#print axioms BGT.Gap.Power.Rotations.Sketch.mass_record
#check BGT.Gap.Power.Rotations.Sketch.harmonic_row
#print axioms BGT.Gap.Power.Rotations.Sketch.harmonic_row
#check BGT.Gap.Power.Rotations.Sketch.pair_trace_bound
#print axioms BGT.Gap.Power.Rotations.Sketch.pair_trace_bound
#check BGT.Gap.Power.Rotations.Sketch.upper_squares
#print axioms BGT.Gap.Power.Rotations.Sketch.upper_squares
#check BGT.Gap.Power.Rotations.Sketch.small_cost
#print axioms BGT.Gap.Power.Rotations.Sketch.small_cost
#check BGT.Gap.Power.Rotations.Sketch.small_debit
#print axioms BGT.Gap.Power.Rotations.Sketch.small_debit
#check BGT.Gap.Power.Rotations.Sketch.RankError.first_weight
#print axioms BGT.Gap.Power.Rotations.Sketch.RankError.first_weight
#check BGT.Gap.Power.Rotations.Sketch.weight_transfer
#print axioms BGT.Gap.Power.Rotations.Sketch.weight_transfer
#check BGT.Gap.Power.Rotations.Pressure.weaken
#print axioms BGT.Gap.Power.Rotations.Pressure.weaken
#check BGT.Gap.Power.Rotations.second_stable
#print axioms BGT.Gap.Power.Rotations.second_stable
#check BGT.Gap.Power.Rotations.SecondBlock.price
#print axioms BGT.Gap.Power.Rotations.SecondBlock.price
#check BGT.Gap.Power.Rotations.SecondBlock.remaining
#print axioms BGT.Gap.Power.Rotations.SecondBlock.remaining
#check BGT.Gap.Power.Rotations.SecondBlock.room
#print axioms BGT.Gap.Power.Rotations.SecondBlock.room
#check BGT.Gap.Power.Rotations.second_left
#print axioms BGT.Gap.Power.Rotations.second_left
#check BGT.Gap.Power.Rotations.second_price
#print axioms BGT.Gap.Power.Rotations.second_price
#check BGT.Gap.Power.Rotations.second_room
#print axioms BGT.Gap.Power.Rotations.second_room
#check BGT.Gap.Power.Rotations.Pressure.adjust
#print axioms BGT.Gap.Power.Rotations.Pressure.adjust
#check BGT.Gap.Power.Rotations.ScalarCells.widen
#print axioms BGT.Gap.Power.Rotations.ScalarCells.widen
#check BGT.Gap.Power.Rotations.SecondBlock.mass
#print axioms BGT.Gap.Power.Rotations.SecondBlock.mass
#check BGT.Gap.Power.Rotations.block_base
#print axioms BGT.Gap.Power.Rotations.block_base
#check BGT.Gap.Power.Rotations.block_limit
#print axioms BGT.Gap.Power.Rotations.block_limit
#check BGT.Gap.Power.Rotations.block_width
#print axioms BGT.Gap.Power.Rotations.block_width
#check BGT.Gap.Power.Rotations.block_δ
#print axioms BGT.Gap.Power.Rotations.block_δ
#check BGT.Gap.Power.Rotations.Sketch.enlarge_both
#print axioms BGT.Gap.Power.Rotations.Sketch.enlarge_both
#check BGT.Gap.Power.Rotations.Sketch.enlarge_comm
#print axioms BGT.Gap.Power.Rotations.Sketch.enlarge_comm
#check BGT.Gap.Power.Rotations.Sketch.enlarge_keep
#print axioms BGT.Gap.Power.Rotations.Sketch.enlarge_keep
#check BGT.Gap.Power.Rotations.Sketch.enlarge_move
#print axioms BGT.Gap.Power.Rotations.Sketch.enlarge_move
#check BGT.Gap.Power.Rotations.Sketch.freeze_precision
#print axioms BGT.Gap.Power.Rotations.Sketch.freeze_precision
#check BGT.Gap.Power.Rotations.Sketch.freeze_relative
#print axioms BGT.Gap.Power.Rotations.Sketch.freeze_relative
#check BGT.Gap.Power.Rotations.Sketch.CaptureBudget.stable
#print axioms BGT.Gap.Power.Rotations.Sketch.CaptureBudget.stable
#check BGT.Gap.Power.Rotations.Sketch.Charge.retain
#print axioms BGT.Gap.Power.Rotations.Sketch.Charge.retain
#check BGT.Gap.Power.Rotations.Sketch.stable_common
#print axioms BGT.Gap.Power.Rotations.Sketch.stable_common
#check BGT.Gap.Power.Rotations.Sketch.stable_cover
#print axioms BGT.Gap.Power.Rotations.Sketch.stable_cover
#check BGT.Gap.Power.Rotations.Sketch.Below.precise
#print axioms BGT.Gap.Power.Rotations.Sketch.Below.precise
#check BGT.Gap.Power.Rotations.Sketch.stable_letter
#print axioms BGT.Gap.Power.Rotations.Sketch.stable_letter
#check BGT.Gap.Power.Rotations.Sketch.stable_word
#print axioms BGT.Gap.Power.Rotations.Sketch.stable_word
#check BGT.Gap.Power.Rotations.Sketch.stable_dim
#print axioms BGT.Gap.Power.Rotations.Sketch.stable_dim
#check BGT.Gap.Power.Rotations.Sketch.stable_fee
#print axioms BGT.Gap.Power.Rotations.Sketch.stable_fee
#check BGT.Gap.Power.Rotations.Sketch.stable_large
#print axioms BGT.Gap.Power.Rotations.Sketch.stable_large
#check BGT.Gap.Power.Rotations.Sketch.stable_limit
#print axioms BGT.Gap.Power.Rotations.Sketch.stable_limit
#check BGT.Gap.Power.Rotations.Sketch.stable_relax
#print axioms BGT.Gap.Power.Rotations.Sketch.stable_relax
#check BGT.Gap.Power.Rotations.Sketch.stable_small
#print axioms BGT.Gap.Power.Rotations.Sketch.stable_small
#check BGT.Gap.Power.Rotations.Sketch.Captures.pull
#print axioms BGT.Gap.Power.Rotations.Sketch.Captures.pull
#check BGT.Gap.Power.Rotations.Sketch.StableRefine
#print axioms BGT.Gap.Power.Rotations.Sketch.StableRefine
#check BGT.Gap.Power.Rotations.Sketch.stable_charge
#print axioms BGT.Gap.Power.Rotations.Sketch.stable_charge
#check BGT.Gap.Power.Rotations.Sketch.stable_square
#print axioms BGT.Gap.Power.Rotations.Sketch.stable_square
#check BGT.Gap.Power.Rotations.Sketch.enlarge_below
#print axioms BGT.Gap.Power.Rotations.Sketch.enlarge_below
#check BGT.Gap.Power.Rotations.Sketch.enlarge_inner
#print axioms BGT.Gap.Power.Rotations.Sketch.enlarge_inner
#check BGT.Gap.Power.Rotations.Sketch.enlarge_pos
#print axioms BGT.Gap.Power.Rotations.Sketch.enlarge_pos
#check BGT.Gap.Power.Rotations.Sketch.enlarge_symm
#print axioms BGT.Gap.Power.Rotations.Sketch.enlarge_symm
#check BGT.Gap.Power.Rotations.Sketch.forbidden_eq
#print axioms BGT.Gap.Power.Rotations.Sketch.forbidden_eq
#check BGT.Gap.Power.Rotations.Sketch.freeze_tagged_stable
#print axioms BGT.Gap.Power.Rotations.Sketch.freeze_tagged_stable
#check BGT.Gap.Power.Rotations.Sketch.Sampling.step_amplify
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.step_amplify
#check BGT.Gap.Power.Rotations.Sketch.Sampling.step_bound
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.step_bound
#check BGT.Gap.Power.Rotations.Sketch.Sampling.step_discard
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.step_discard
#check BGT.Gap.Power.Rotations.Sketch.Sampling.step_half
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.step_half
#check BGT.Gap.Power.Rotations.Sketch.Sampling.step_identity
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.step_identity
#check BGT.Gap.Power.Rotations.Sketch.Sampling.step_input
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.step_input
#check BGT.Gap.Power.Rotations.Sketch.Sampling.step_good
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.step_good
#check BGT.Gap.Power.Rotations.Sketch.Sampling.step_law
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.step_law
#check BGT.Gap.Power.Rotations.Sketch.Sampling.step_mean
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.step_mean
#check BGT.Gap.Power.Rotations.Sketch.Sampling.Mixes.step
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.Mixes.step
#check BGT.Gap.Power.Rotations.Sketch.Sampling.StepMix.cross
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.StepMix.cross
#check BGT.Gap.Power.Rotations.Sketch.Sampling.step_partition
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.step_partition
#check BGT.Gap.Power.Rotations.Sketch.Sampling.step_record
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.step_record
#check BGT.Gap.Power.Rotations.Sketch.Sampling.step_rise
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.step_rise
#check BGT.Gap.Power.Rotations.Tracks.corner_column
#print axioms BGT.Gap.Power.Rotations.Tracks.corner_column
#check BGT.Gap.Power.Rotations.Tracks.off_diagonal
#print axioms BGT.Gap.Power.Rotations.Tracks.off_diagonal
#check BGT.Gap.Power.Rotations.corner_bound
#print axioms BGT.Gap.Power.Rotations.corner_bound
#check BGT.Gap.Power.Rotations.Sketch.CutGram.Ledger.restricted_pay
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.Ledger.restricted_pay
#check BGT.Gap.Power.Rotations.Sketch.CutGram.diagonal_close
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.diagonal_close
#check BGT.Gap.Power.Rotations.Sketch.CutGram.diagonal_dust
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.diagonal_dust
#check BGT.Gap.Power.Rotations.Sketch.CutGram.tier_diagonal
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.tier_diagonal
#check BGT.Gap.Power.Rotations.Sketch.CutGram.DiagonalLift.contract_error
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.DiagonalLift.contract_error
#check BGT.Gap.Power.Rotations.Sketch.CutGram.DiagonalLift.estimate
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.DiagonalLift.estimate
#check BGT.Gap.Power.Rotations.Sketch.CutGram.DiagonalLift.injective
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.DiagonalLift.injective
#check BGT.Gap.Power.Rotations.Sketch.CutGram.DiagonalLift.update_fill
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.DiagonalLift.update_fill
#check BGT.Gap.Power.Rotations.Sketch.CutGram.diagonal_reduced
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.diagonal_reduced
#check BGT.Gap.Power.Rotations.Sketch.CutGram.gate_move
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.gate_move
#check BGT.Gap.Power.Rotations.Sketch.CutGram.gate_pair
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.gate_pair
#check BGT.Gap.Power.Rotations.Sketch.CutGram.DiagonalLift.slice_error
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.DiagonalLift.slice_error
#check BGT.Gap.Power.Rotations.Sketch.CutGram.DiagonalLift.slice_point
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.DiagonalLift.slice_point
#check BGT.Gap.Power.Rotations.Sketch.CutGram.DiagonalLift.slice_piece
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.DiagonalLift.slice_piece
#check BGT.Gap.Power.Rotations.Sketch.CutGram.DiagonalLift.removal
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.DiagonalLift.removal
#check BGT.Gap.Power.Rotations.Sketch.CutGram.peel_new
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.peel_new
#check BGT.Gap.Power.Rotations.Sketch.CutGram.peel_old
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.peel_old
#check BGT.Gap.Power.Rotations.Sketch.CutGram.DiagonalLift.contracted
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.DiagonalLift.contracted
#check BGT.Gap.Power.Rotations.Sketch.CutGram.DiagonalLift.slice
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.DiagonalLift.slice
#check BGT.Gap.Power.Rotations.Sketch.CutGram.diagonal_incident
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.diagonal_incident
#check BGT.Gap.Power.Rotations.Sketch.CutGram.restricted_square
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.restricted_square
#check BGT.Gap.Power.Rotations.Sketch.CutGram.DiagonalLift.restrict_tail
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.DiagonalLift.restrict_tail
#check BGT.Gap.Power.Rotations.Sketch.CutGram.ignored_tail
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.ignored_tail
#check BGT.Gap.Power.Rotations.Sketch.CutGram.diagonal_tests
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.diagonal_tests
#check BGT.Gap.Power.Rotations.Sketch.CutGram.gate_energy
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.gate_energy
#check BGT.Gap.Power.Rotations.Sketch.CutGram.gate_zero
#print axioms BGT.Gap.Power.Rotations.Sketch.CutGram.gate_zero
#check BGT.Gap.Power.Rotations.Sketch.Disc.real_sum
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.real_sum
#check BGT.Gap.Power.Rotations.Sketch.Disc.return_cancel
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.return_cancel
#check BGT.Gap.Power.Rotations.Sketch.Disc.signal_silent
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.signal_silent
#check BGT.Gap.Power.Rotations.Sketch.Disc.silent.zero
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.silent.zero
#check BGT.Gap.Power.Rotations.Sketch.Disc.twice_real
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.twice_real
#check BGT.Gap.Power.Rotations.Sketch.Disc.return_limit
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.return_limit
#check BGT.Gap.Power.Rotations.Sketch.Disc.return_room
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.return_room
#check BGT.Gap.Power.Rotations.Sketch.Disc.jump_balance
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.jump_balance
#check BGT.Gap.Power.Rotations.Sketch.Disc.jump_unit
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.jump_unit
#check BGT.Gap.Power.Rotations.Sketch.Disc.linear_energy
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.linear_energy
#check BGT.Gap.Power.Rotations.Sketch.Disc.wave_combo
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.wave_combo
#check BGT.Gap.Power.Rotations.Sketch.Disc.wave_rotate
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.wave_rotate
#check BGT.Gap.Power.Rotations.Sketch.Disc.jump_diff
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.jump_diff
#check BGT.Gap.Power.Rotations.Sketch.Disc.jump_small
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.jump_small
#check BGT.Gap.Power.Rotations.Sketch.Disc.real_half
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.real_half
#check BGT.Gap.Power.Rotations.Sketch.Disc.no_alias
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.no_alias
#check BGT.Gap.Power.Rotations.Sketch.Disc.signal_form
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.signal_form
#check BGT.Gap.Power.Rotations.Sketch.Disc.silence
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.silence
#check BGT.Gap.Power.Rotations.Sketch.Disc.silent.right
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.silent.right
#check BGT.Gap.Power.Rotations.Sketch.Disc.return_pay
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.return_pay
#check BGT.Gap.Power.Rotations.Sketch.Disc.small_tail
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.small_tail
#check BGT.Gap.Power.Rotations.Sketch.Disc.return_radius
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.return_radius
#check BGT.Gap.Power.Rotations.Sketch.Disc.return_scale
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.return_scale
#check BGT.Gap.Power.Rotations.Sketch.Disc.renew
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.renew
#check BGT.Gap.Power.Rotations.Sketch.Disc.renew_low
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.renew_low
#check BGT.Gap.Power.Rotations.Sketch.Disc.traceAt_bound
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.traceAt_bound
#check BGT.Gap.Power.Rotations.Sketch.Disc.Quiet.energy
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.Quiet.energy
#check BGT.Gap.Power.Rotations.Sketch.Disc.Quiet.pay
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.Quiet.pay
#check BGT.Gap.Power.Rotations.Sketch.Disc.wave_drop
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.wave_drop
#check BGT.Gap.Power.Rotations.Sketch.Disc.wave_shift
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.wave_shift
#check BGT.Gap.Power.Rotations.Sketch.Disc.wave_term
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.wave_term
#check BGT.Gap.Power.Rotations.Sketch.Disc.quiet_size
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.quiet_size
#check BGT.Gap.Power.Rotations.Sketch.Disc.away_norm
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.away_norm
#check BGT.Gap.Power.Rotations.Sketch.Disc.away_square
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.away_square
#check BGT.Gap.Power.Rotations.Sketch.Disc.away_trace
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.away_trace
#check BGT.Gap.Power.Rotations.Sketch.Disc.split_frame
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.split_frame
#check BGT.Gap.Power.Rotations.Sketch.Disc.visit_bound
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.visit_bound
#check BGT.Gap.Power.Rotations.Sketch.Disc.jump_near
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.jump_near
#check BGT.Gap.Power.Rotations.Sketch.Disc.jump_short
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.jump_short
#check BGT.Gap.Power.Rotations.Sketch.Disc.traceAt_series
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.traceAt_series
#check BGT.Gap.Power.Rotations.Sketch.Disc.signal_trim
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.signal_trim
#check BGT.Gap.Power.Rotations.Sketch.Disc.trim_energy
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.trim_energy
#check BGT.Gap.Power.Rotations.Sketch.Disc.trim_light
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.trim_light
#check BGT.Gap.Power.Rotations.Sketch.Disc.wave_balance
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.wave_balance
#check BGT.Gap.Power.Rotations.Sketch.Disc.wave_next
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.wave_next
#check BGT.Gap.Power.Rotations.Sketch.Disc.wave_output
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.wave_output
#check BGT.Gap.Power.Rotations.Sketch.Disc.wave_trace
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.wave_trace
#check BGT.Gap.Power.Rotations.depth_digits
#print axioms BGT.Gap.Power.Rotations.depth_digits
#check BGT.Gap.Power.Rotations.depth_falls
#print axioms BGT.Gap.Power.Rotations.depth_falls
#check BGT.Gap.Power.Rotations.depth_positive
#print axioms BGT.Gap.Power.Rotations.depth_positive
#check BGT.Gap.Power.Rotations.rank_next
#print axioms BGT.Gap.Power.Rotations.rank_next
#check BGT.Gap.Power.Rotations.SecondBlock.scale
#print axioms BGT.Gap.Power.Rotations.SecondBlock.scale
#check BGT.Gap.Power.Rotations.rank_cost
#print axioms BGT.Gap.Power.Rotations.rank_cost
#check BGT.Gap.Power.Rotations.rank_entry
#print axioms BGT.Gap.Power.Rotations.rank_entry
#check BGT.Gap.Power.Rotations.rank_time
#print axioms BGT.Gap.Power.Rotations.rank_time
#check BGT.Gap.Power.Rotations.Sketch.rank_packing
#print axioms BGT.Gap.Power.Rotations.Sketch.rank_packing
#check BGT.Gap.Power.Rotations.blockRank_base
#print axioms BGT.Gap.Power.Rotations.blockRank_base
#check BGT.Gap.Power.Rotations.blockRank_budget
#print axioms BGT.Gap.Power.Rotations.blockRank_budget
#check BGT.Gap.Power.Rotations.blockRank_steps
#print axioms BGT.Gap.Power.Rotations.blockRank_steps
#check BGT.Gap.Power.Rotations.splitAt_mono
#print axioms BGT.Gap.Power.Rotations.splitAt_mono
#check BGT.Gap.Power.Rotations.rank_selection
#print axioms BGT.Gap.Power.Rotations.rank_selection
#check BGT.Gap.Power.Rotations.rank_stop
#print axioms BGT.Gap.Power.Rotations.rank_stop
#check BGT.Gap.Power.Rotations.Sketch.rank_floor
#print axioms BGT.Gap.Power.Rotations.Sketch.rank_floor
#check BGT.Gap.Power.covered_products_exact
#print axioms BGT.Gap.Power.covered_products_exact
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.Moments.perm
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.Moments.perm
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.product_small
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.product_small
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.trial_bound
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.trial_bound
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.trial_one
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.trial_one
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.trial_small
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.trial_small
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.average_abs
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.average_abs
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.average_one
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.average_one
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.detector_one
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.detector_one
#check BGT.Gap.Power.Rotations.Sketch.rank_scale
#print axioms BGT.Gap.Power.Rotations.Sketch.rank_scale
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.stamp_price
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.stamp_price
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.stamp_close
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.stamp_close
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.stamp_sets
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.stamp_sets
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.bin_tuples
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.bin_tuples
#check BGT.Gap.Power.Rotations.Sketch.rank_lines
#print axioms BGT.Gap.Power.Rotations.Sketch.rank_lines
#check BGT.Gap.Power.Rotations.Sketch.few_expensive
#print axioms BGT.Gap.Power.Rotations.Sketch.few_expensive
#check BGT.Gap.Power.Rotations.Sketch.selective_squares
#print axioms BGT.Gap.Power.Rotations.Sketch.selective_squares
#check BGT.Gap.Power.Rotations.Sketch.ScalarCells.pair_rectangle
#print axioms BGT.Gap.Power.Rotations.Sketch.ScalarCells.pair_rectangle
#check BGT.Gap.Power.Rotations.record_rectangle
#print axioms BGT.Gap.Power.Rotations.record_rectangle
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.robust_circle_parts
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.robust_circle_parts
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.robust_real_part
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.robust_real_part
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.robust_real_parts
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.robust_real_parts
#check BGT.Gap.Power.Rotations.Sketch.Sampling.stair_ramp
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.stair_ramp
#check BGT.Gap.Power.Rotations.rank_huge_ratio
#print axioms BGT.Gap.Power.Rotations.rank_huge_ratio
#check BGT.Gap.Power.Rotations.rank_power_room
#print axioms BGT.Gap.Power.Rotations.rank_power_room
#check BGT.Gap.Power.Rotations.fixed_cost
#print axioms BGT.Gap.Power.Rotations.fixed_cost
#check BGT.Gap.Power.Rotations.no_split_after
#print axioms BGT.Gap.Power.Rotations.no_split_after
#check BGT.Gap.Power.Rotations.power_add
#print axioms BGT.Gap.Power.Rotations.power_add
#check BGT.Gap.Power.Rotations.word_moves
#print axioms BGT.Gap.Power.Rotations.word_moves
#check BGT.Gap.Power.Rotations.weak_dim
#print axioms BGT.Gap.Power.Rotations.weak_dim
#check BGT.Gap.Power.Rotations.Sketch.defect_symm
#print axioms BGT.Gap.Power.Rotations.Sketch.defect_symm
#check BGT.Gap.Power.Rotations.Sketch.sample_symm
#print axioms BGT.Gap.Power.Rotations.Sketch.sample_symm
#check BGT.Gap.Power.Rotations.Sketch.columns_projected
#print axioms BGT.Gap.Power.Rotations.Sketch.columns_projected
#check BGT.Gap.Power.Rotations.Sketch.moved_scaled
#print axioms BGT.Gap.Power.Rotations.Sketch.moved_scaled
#check BGT.Gap.Power.Rotations.Sketch.Tangent.cayley_apply
#print axioms BGT.Gap.Power.Rotations.Sketch.Tangent.cayley_apply
#check BGT.Gap.Power.Rotations.Sketch.Tangent.cayley_comm
#print axioms BGT.Gap.Power.Rotations.Sketch.Tangent.cayley_comm
#check BGT.Gap.Power.Rotations.Sketch.Tangent.contract
#print axioms BGT.Gap.Power.Rotations.Sketch.Tangent.contract
#check BGT.Gap.Power.Rotations.Sketch.Tangent.inj
#print axioms BGT.Gap.Power.Rotations.Sketch.Tangent.inj
#check BGT.Gap.Power.Rotations.Sketch.Tangent.lower
#print axioms BGT.Gap.Power.Rotations.Sketch.Tangent.lower
#check BGT.Gap.Power.Rotations.Sketch.Tangent.perp
#print axioms BGT.Gap.Power.Rotations.Sketch.Tangent.perp
#check BGT.Gap.Power.Rotations.Sketch.Tangent.shift_norm
#print axioms BGT.Gap.Power.Rotations.Sketch.Tangent.shift_norm
#check BGT.Gap.Power.Rotations.Sketch.shift_apply
#print axioms BGT.Gap.Power.Rotations.Sketch.shift_apply
#check BGT.Gap.Power.Rotations.Sketch.shift_comm
#print axioms BGT.Gap.Power.Rotations.Sketch.shift_comm
#check BGT.Gap.Power.Rotations.Sketch.MatrixWord.adj
#print axioms BGT.Gap.Power.Rotations.Sketch.MatrixWord.adj
#check BGT.Gap.Power.Rotations.Sketch.Tangent.matrix
#print axioms BGT.Gap.Power.Rotations.Sketch.Tangent.matrix
#check BGT.Gap.Power.Rotations.Sketch.mul_small
#print axioms BGT.Gap.Power.Rotations.Sketch.mul_small
#check BGT.Gap.Power.Rotations.Sketch.spun_deriv
#print axioms BGT.Gap.Power.Rotations.Sketch.spun_deriv
#check BGT.Gap.Power.Rotations.Sketch.spun_small
#print axioms BGT.Gap.Power.Rotations.Sketch.spun_small
#check BGT.Gap.Power.Rotations.Sketch.Tangent.power_left
#print axioms BGT.Gap.Power.Rotations.Sketch.Tangent.power_left
#check BGT.Gap.Power.Rotations.Sketch.Weight.mul
#print axioms BGT.Gap.Power.Rotations.Sketch.Weight.mul
#check BGT.Gap.Power.Rotations.Sketch.Weight.sub
#print axioms BGT.Gap.Power.Rotations.Sketch.Weight.sub
#check BGT.Gap.Power.Rotations.Sketch.tau_reverse_succ
#print axioms BGT.Gap.Power.Rotations.Sketch.tau_reverse_succ
#check BGT.Gap.Power.Rotations.Sketch.weight_sum
#print axioms BGT.Gap.Power.Rotations.Sketch.weight_sum
#check BGT.Gap.Power.Rotations.Sketch.atom_witness
#print axioms BGT.Gap.Power.Rotations.Sketch.atom_witness
#check BGT.Gap.Power.Rotations.Sketch.error_expectation
#print axioms BGT.Gap.Power.Rotations.Sketch.error_expectation
#check BGT.Gap.Power.Rotations.Sketch.sumErrors_nonneg
#print axioms BGT.Gap.Power.Rotations.Sketch.sumErrors_nonneg
#check BGT.Gap.Power.Rotations.Sketch.code_estimate
#print axioms BGT.Gap.Power.Rotations.Sketch.code_estimate
#check BGT.Gap.Power.Rotations.Sketch.exp_to_two
#print axioms BGT.Gap.Power.Rotations.Sketch.exp_to_two
#check BGT.Gap.Power.Rotations.Sketch.partTrace_bound
#print axioms BGT.Gap.Power.Rotations.Sketch.partTrace_bound
#check BGT.Gap.Power.Rotations.Sketch.plane_adj
#print axioms BGT.Gap.Power.Rotations.Sketch.plane_adj
#check BGT.Gap.Power.Rotations.Sketch.plane_product
#print axioms BGT.Gap.Power.Rotations.Sketch.plane_product
#check BGT.Gap.Power.Rotations.Sketch.plane_small
#print axioms BGT.Gap.Power.Rotations.Sketch.plane_small
#check BGT.Gap.Power.Rotations.Sketch.plane_spin
#print axioms BGT.Gap.Power.Rotations.Sketch.plane_spin
#check BGT.Gap.Power.Rotations.Sketch.plane_trace
#print axioms BGT.Gap.Power.Rotations.Sketch.plane_trace
#check BGT.Gap.Power.Rotations.Sketch.realTr_rect
#print axioms BGT.Gap.Power.Rotations.Sketch.realTr_rect
#check BGT.Gap.Power.Rotations.Sketch.restrictOp_inner
#print axioms BGT.Gap.Power.Rotations.Sketch.restrictOp_inner
#check BGT.Gap.Power.Rotations.Sketch.restrictOp_small
#print axioms BGT.Gap.Power.Rotations.Sketch.restrictOp_small
#check BGT.Gap.Power.Rotations.Sketch.PlaneTest.part
#print axioms BGT.Gap.Power.Rotations.Sketch.PlaneTest.part
#check BGT.Gap.Power.Rotations.Sketch.PlaneTest.many_parts
#print axioms BGT.Gap.Power.Rotations.Sketch.PlaneTest.many_parts
#check BGT.Gap.Power.Rotations.Sketch.atom_high
#print axioms BGT.Gap.Power.Rotations.Sketch.atom_high
#check BGT.Gap.Power.Rotations.Sketch.many_above
#print axioms BGT.Gap.Power.Rotations.Sketch.many_above
#check BGT.Gap.Power.Rotations.Sketch.PartOrbit.nonempty
#print axioms BGT.Gap.Power.Rotations.Sketch.PartOrbit.nonempty
#check BGT.Gap.Power.Rotations.Sketch.PlaneTest.part_orbit
#print axioms BGT.Gap.Power.Rotations.Sketch.PlaneTest.part_orbit
#check BGT.Gap.Power.Rotations.Sketch.retain_loss
#print axioms BGT.Gap.Power.Rotations.Sketch.retain_loss
#check BGT.Gap.Power.Rotations.Sketch.testFactor_pos
#print axioms BGT.Gap.Power.Rotations.Sketch.testFactor_pos
#check BGT.Gap.Power.Rotations.Sketch.test_bias_pos
#print axioms BGT.Gap.Power.Rotations.Sketch.test_bias_pos
#check BGT.Gap.Power.Rotations.Sketch.test_error_pos
#print axioms BGT.Gap.Power.Rotations.Sketch.test_error_pos
#check BGT.Gap.Power.Rotations.Sketch.tests_move
#print axioms BGT.Gap.Power.Rotations.Sketch.tests_move
#check BGT.Gap.Power.Rotations.Sketch.tests_net
#print axioms BGT.Gap.Power.Rotations.Sketch.tests_net
#check BGT.Gap.Power.Rotations.Sketch.Respects.prev
#print axioms BGT.Gap.Power.Rotations.Sketch.Respects.prev
#check BGT.Gap.Power.Rotations.Sketch.kept_near
#print axioms BGT.Gap.Power.Rotations.Sketch.kept_near
#check BGT.Gap.Power.Rotations.Sketch.step_card
#print axioms BGT.Gap.Power.Rotations.Sketch.step_card
#check BGT.Gap.Power.Rotations.Sketch.PartOrbit.covers_product
#print axioms BGT.Gap.Power.Rotations.Sketch.PartOrbit.covers_product
#check BGT.Gap.Power.Rotations.Sketch.PartOrbit.lower
#print axioms BGT.Gap.Power.Rotations.Sketch.PartOrbit.lower
#check BGT.Gap.Power.Rotations.Sketch.avoid_exception
#print axioms BGT.Gap.Power.Rotations.Sketch.avoid_exception
#check BGT.Gap.Power.Rotations.Sketch.basis_pick
#print axioms BGT.Gap.Power.Rotations.Sketch.basis_pick
#check BGT.Gap.Power.Rotations.Sketch.basis_price
#print axioms BGT.Gap.Power.Rotations.Sketch.basis_price
#check BGT.Gap.Power.Rotations.Sketch.basis_test_le
#print axioms BGT.Gap.Power.Rotations.Sketch.basis_test_le
#check BGT.Gap.Power.Rotations.Sketch.basis_total
#print axioms BGT.Gap.Power.Rotations.Sketch.basis_total
#check BGT.Gap.Power.Rotations.Sketch.capAxis_bound
#print axioms BGT.Gap.Power.Rotations.Sketch.capAxis_bound
#check BGT.Gap.Power.Rotations.Sketch.Allowed.motion
#print axioms BGT.Gap.Power.Rotations.Sketch.Allowed.motion
#check BGT.Gap.Power.Rotations.Sketch.relative_mono
#print axioms BGT.Gap.Power.Rotations.Sketch.relative_mono
#check BGT.Gap.Power.Rotations.Sketch.weak_nontrivial
#print axioms BGT.Gap.Power.Rotations.Sketch.weak_nontrivial
#check BGT.Gap.Power.Rotations.Sketch.slack_grows
#print axioms BGT.Gap.Power.Rotations.Sketch.slack_grows
#check BGT.Gap.Power.Rotations.Sketch.slack_mono
#print axioms BGT.Gap.Power.Rotations.Sketch.slack_mono
#check BGT.Gap.Power.Rotations.Sketch.slack_pos
#print axioms BGT.Gap.Power.Rotations.Sketch.slack_pos
#check BGT.Gap.Power.Rotations.Sketch.weak_delta
#print axioms BGT.Gap.Power.Rotations.Sketch.weak_delta
#check BGT.Gap.Power.Rotations.Sketch.weak_tiny
#print axioms BGT.Gap.Power.Rotations.Sketch.weak_tiny
#check BGT.Gap.Power.Rotations.Sketch.weak_error
#print axioms BGT.Gap.Power.Rotations.Sketch.weak_error
#check BGT.Gap.Power.Rotations.Sketch.WeakFamily.index
#print axioms BGT.Gap.Power.Rotations.Sketch.WeakFamily.index
#check BGT.Gap.Power.Rotations.Sketch.WeakFamily.ne
#print axioms BGT.Gap.Power.Rotations.Sketch.WeakFamily.ne
#check BGT.Gap.Power.Rotations.Sketch.WeakLaw.index
#print axioms BGT.Gap.Power.Rotations.Sketch.WeakLaw.index
#check BGT.Gap.Power.Rotations.Sketch.height_pos
#print axioms BGT.Gap.Power.Rotations.Sketch.height_pos
#check BGT.Gap.Power.Rotations.Sketch.peakList_integrable
#print axioms BGT.Gap.Power.Rotations.Sketch.peakList_integrable
#check BGT.Gap.Power.Rotations.Sketch.peakList_nonneg
#print axioms BGT.Gap.Power.Rotations.Sketch.peakList_nonneg
#check BGT.Gap.Power.Rotations.Sketch.peak_transfer
#print axioms BGT.Gap.Power.Rotations.Sketch.peak_transfer
#check BGT.Gap.Power.Rotations.Sketch.energy_length
#print axioms BGT.Gap.Power.Rotations.Sketch.energy_length
#check BGT.Gap.Power.Rotations.Sketch.energy_margin
#print axioms BGT.Gap.Power.Rotations.Sketch.energy_margin
#check BGT.Gap.Power.Rotations.Sketch.offAxis_hit
#print axioms BGT.Gap.Power.Rotations.Sketch.offAxis_hit
#check BGT.Gap.Power.Rotations.Sketch.offAxis_small
#print axioms BGT.Gap.Power.Rotations.Sketch.offAxis_small
#check BGT.Gap.Power.Rotations.Sketch.bary_change
#print axioms BGT.Gap.Power.Rotations.Sketch.bary_change
#check BGT.Gap.Power.Rotations.Sketch.bary_le
#print axioms BGT.Gap.Power.Rotations.Sketch.bary_le
#check BGT.Gap.Power.Rotations.Sketch.loss_hit
#print axioms BGT.Gap.Power.Rotations.Sketch.loss_hit
#check BGT.Gap.Power.Rotations.Sketch.loss_nonneg
#print axioms BGT.Gap.Power.Rotations.Sketch.loss_nonneg
#check BGT.Gap.Power.Rotations.Sketch.loss_cont
#print axioms BGT.Gap.Power.Rotations.Sketch.loss_cont
#check BGT.Gap.Power.Rotations.Sketch.loss_integrable
#print axioms BGT.Gap.Power.Rotations.Sketch.loss_integrable
#check BGT.Gap.Power.Rotations.Sketch.loss_le
#print axioms BGT.Gap.Power.Rotations.Sketch.loss_le
#check BGT.Gap.Power.Rotations.Sketch.offAxis_cont
#print axioms BGT.Gap.Power.Rotations.Sketch.offAxis_cont
#check BGT.Gap.Power.Rotations.Sketch.atom_positive
#print axioms BGT.Gap.Power.Rotations.Sketch.atom_positive
#check BGT.Gap.Power.Rotations.Sketch.exp_logSum
#print axioms BGT.Gap.Power.Rotations.Sketch.exp_logSum
#check BGT.Gap.Power.Rotations.Sketch.gibbs_exp
#print axioms BGT.Gap.Power.Rotations.Sketch.gibbs_exp
#check BGT.Gap.Power.Rotations.Sketch.gibbs_zero
#print axioms BGT.Gap.Power.Rotations.Sketch.gibbs_zero
#check BGT.Gap.Power.Rotations.Sketch.positive_mean
#print axioms BGT.Gap.Power.Rotations.Sketch.positive_mean
#check BGT.Gap.Power.Rotations.Sketch.exp_mean
#print axioms BGT.Gap.Power.Rotations.Sketch.exp_mean
#check BGT.Gap.Power.Rotations.Sketch.logSum_base
#print axioms BGT.Gap.Power.Rotations.Sketch.logSum_base
#check BGT.Gap.Power.Rotations.Sketch.logSum_move
#print axioms BGT.Gap.Power.Rotations.Sketch.logSum_move
#check BGT.Gap.Power.Rotations.Sketch.mean_mono
#print axioms BGT.Gap.Power.Rotations.Sketch.mean_mono
#check BGT.Gap.Power.Rotations.Sketch.mean_neg
#print axioms BGT.Gap.Power.Rotations.Sketch.mean_neg
#check BGT.Gap.Power.Rotations.Sketch.mean_sub
#print axioms BGT.Gap.Power.Rotations.Sketch.mean_sub
#check BGT.Gap.Power.Rotations.Sketch.tilt_gain
#print axioms BGT.Gap.Power.Rotations.Sketch.tilt_gain
#check BGT.Gap.Power.Rotations.Sketch.exp_change
#print axioms BGT.Gap.Power.Rotations.Sketch.exp_change
#check BGT.Gap.Power.Rotations.Sketch.exp_sub_upper
#print axioms BGT.Gap.Power.Rotations.Sketch.exp_sub_upper
#check BGT.Gap.Power.Rotations.Sketch.gibbs_mass
#print axioms BGT.Gap.Power.Rotations.Sketch.gibbs_mass
#check BGT.Gap.Power.Rotations.Sketch.dyad_id
#print axioms BGT.Gap.Power.Rotations.Sketch.dyad_id
#check BGT.Gap.Power.Rotations.Sketch.dyad_inner
#print axioms BGT.Gap.Power.Rotations.Sketch.dyad_inner
#check BGT.Gap.Power.Rotations.Sketch.dyad_le
#print axioms BGT.Gap.Power.Rotations.Sketch.dyad_le
#check BGT.Gap.Power.Rotations.Sketch.dyad_norm
#print axioms BGT.Gap.Power.Rotations.Sketch.dyad_norm
#check BGT.Gap.Power.Rotations.Sketch.dyad_sub
#print axioms BGT.Gap.Power.Rotations.Sketch.dyad_sub
#check BGT.Gap.Power.Rotations.Sketch.second_id
#print axioms BGT.Gap.Power.Rotations.Sketch.second_id
#check BGT.Gap.Power.Rotations.Sketch.second_le
#print axioms BGT.Gap.Power.Rotations.Sketch.second_le
#check BGT.Gap.Power.Rotations.Sketch.second_test
#print axioms BGT.Gap.Power.Rotations.Sketch.second_test
#check BGT.Gap.Power.Rotations.Sketch.dyad_test
#print axioms BGT.Gap.Power.Rotations.Sketch.dyad_test
#check BGT.Gap.Power.Rotations.Sketch.output_change
#print axioms BGT.Gap.Power.Rotations.Sketch.output_change
#check BGT.Gap.Power.Rotations.Sketch.output_le
#print axioms BGT.Gap.Power.Rotations.Sketch.output_le
#check BGT.Gap.Power.Rotations.Sketch.response_change
#print axioms BGT.Gap.Power.Rotations.Sketch.response_change
#check BGT.Gap.Power.Rotations.Sketch.response_le
#print axioms BGT.Gap.Power.Rotations.Sketch.response_le
#check BGT.Gap.Power.Rotations.Sketch.utility_change
#print axioms BGT.Gap.Power.Rotations.Sketch.utility_change
#check BGT.Gap.Power.Rotations.Sketch.output_change_penalty
#print axioms BGT.Gap.Power.Rotations.Sketch.output_change_penalty
#check BGT.Gap.Power.Rotations.Sketch.utility_mean
#print axioms BGT.Gap.Power.Rotations.Sketch.utility_mean
#check BGT.Gap.Power.Rotations.Sketch.output_cont
#print axioms BGT.Gap.Power.Rotations.Sketch.output_cont
#check BGT.Gap.Power.Rotations.Sketch.response_cont
#print axioms BGT.Gap.Power.Rotations.Sketch.response_cont
#check BGT.Gap.Power.Rotations.Sketch.response_move
#print axioms BGT.Gap.Power.Rotations.Sketch.response_move
#check BGT.Gap.Power.Rotations.Sketch.reward_cont
#print axioms BGT.Gap.Power.Rotations.Sketch.reward_cont
#check BGT.Gap.Power.Rotations.Sketch.reward_eq
#print axioms BGT.Gap.Power.Rotations.Sketch.reward_eq
#check BGT.Gap.Power.Rotations.Sketch.reward_le
#print axioms BGT.Gap.Power.Rotations.Sketch.reward_le
#check BGT.Gap.Power.Rotations.Sketch.reward_move
#print axioms BGT.Gap.Power.Rotations.Sketch.reward_move
#check BGT.Gap.Power.Rotations.Sketch.reward_norm
#print axioms BGT.Gap.Power.Rotations.Sketch.reward_norm
#check BGT.Gap.Power.Rotations.Sketch.reward_rot
#print axioms BGT.Gap.Power.Rotations.Sketch.reward_rot
#check BGT.Gap.Power.Rotations.Sketch.potential_cont
#print axioms BGT.Gap.Power.Rotations.Sketch.potential_cont
#check BGT.Gap.Power.Rotations.Sketch.potential_move
#print axioms BGT.Gap.Power.Rotations.Sketch.potential_move
#check BGT.Gap.Power.Rotations.Sketch.interim_id
#print axioms BGT.Gap.Power.Rotations.Sketch.interim_id
#check BGT.Gap.Power.Rotations.Sketch.interim_inner
#print axioms BGT.Gap.Power.Rotations.Sketch.interim_inner
#check BGT.Gap.Power.Rotations.Sketch.interim_le
#print axioms BGT.Gap.Power.Rotations.Sketch.interim_le
#check BGT.Gap.Power.Rotations.Sketch.interim_move
#print axioms BGT.Gap.Power.Rotations.Sketch.interim_move
#check BGT.Gap.Power.Rotations.Sketch.matrix_int
#print axioms BGT.Gap.Power.Rotations.Sketch.matrix_int
#check BGT.Gap.Power.Rotations.Sketch.correction_mono
#print axioms BGT.Gap.Power.Rotations.Sketch.correction_mono
#check BGT.Gap.Power.Rotations.Sketch.mixture_id
#print axioms BGT.Gap.Power.Rotations.Sketch.mixture_id
#check BGT.Gap.Power.Rotations.Sketch.mixture_le
#print axioms BGT.Gap.Power.Rotations.Sketch.mixture_le
#check BGT.Gap.Power.Rotations.Sketch.mixture_move
#print axioms BGT.Gap.Power.Rotations.Sketch.mixture_move
#check BGT.Gap.Power.Rotations.Sketch.penalty_norm
#print axioms BGT.Gap.Power.Rotations.Sketch.penalty_norm
#check BGT.Gap.Power.Rotations.Sketch.gaussLp
#print axioms BGT.Gap.Power.Rotations.Sketch.gaussLp
#check BGT.Gap.Power.Rotations.Sketch.gaussNorm
#print axioms BGT.Gap.Power.Rotations.Sketch.gaussNorm
#check BGT.Gap.Power.Rotations.Sketch.gaussNorm_le
#print axioms BGT.Gap.Power.Rotations.Sketch.gaussNorm_le
#check BGT.Gap.Power.Rotations.Sketch.gaussPow
#print axioms BGT.Gap.Power.Rotations.Sketch.gaussPow
#check BGT.Gap.Power.Rotations.Sketch.gauss_coord_int
#print axioms BGT.Gap.Power.Rotations.Sketch.gauss_coord_int
#check BGT.Gap.Power.Rotations.Sketch.gauss_sq
#print axioms BGT.Gap.Power.Rotations.Sketch.gauss_sq
#check BGT.Gap.Power.Rotations.Sketch.parseval_real
#print axioms BGT.Gap.Power.Rotations.Sketch.parseval_real
#check BGT.Gap.Power.Rotations.Sketch.basis_dyads
#print axioms BGT.Gap.Power.Rotations.Sketch.basis_dyads
#check BGT.Gap.Power.Rotations.Sketch.basis_moment
#print axioms BGT.Gap.Power.Rotations.Sketch.basis_moment
#check BGT.Gap.Power.Rotations.Sketch.interim_upper
#print axioms BGT.Gap.Power.Rotations.Sketch.interim_upper
#check BGT.Gap.Power.Rotations.Sketch.rotated_dyads
#print axioms BGT.Gap.Power.Rotations.Sketch.rotated_dyads
#check BGT.Gap.Power.Rotations.Sketch.balance_axis
#print axioms BGT.Gap.Power.Rotations.Sketch.balance_axis
#check BGT.Gap.Power.Rotations.Sketch.balance_distance
#print axioms BGT.Gap.Power.Rotations.Sketch.balance_distance
#check BGT.Gap.Power.Rotations.Sketch.bary_sq
#print axioms BGT.Gap.Power.Rotations.Sketch.bary_sq
#check BGT.Gap.Power.Rotations.Sketch.offAxis_sq
#print axioms BGT.Gap.Power.Rotations.Sketch.offAxis_sq
#check BGT.Gap.Power.Rotations.Sketch.radial_sq
#print axioms BGT.Gap.Power.Rotations.Sketch.radial_sq
#check BGT.Gap.Power.Rotations.Sketch.transverse_cont
#print axioms BGT.Gap.Power.Rotations.Sketch.transverse_cont
#check BGT.Gap.Power.Rotations.Sketch.transverse_le
#print axioms BGT.Gap.Power.Rotations.Sketch.transverse_le
#check BGT.Gap.Power.Rotations.Sketch.transverse_sq
#print axioms BGT.Gap.Power.Rotations.Sketch.transverse_sq
#check BGT.Gap.Power.Rotations.Sketch.dyad_cont
#print axioms BGT.Gap.Power.Rotations.Sketch.dyad_cont
#check BGT.Gap.Power.Rotations.Sketch.dyad_int
#print axioms BGT.Gap.Power.Rotations.Sketch.dyad_int
#check BGT.Gap.Power.Rotations.Sketch.moment_bound
#print axioms BGT.Gap.Power.Rotations.Sketch.moment_bound
#check BGT.Gap.Power.Rotations.Sketch.moment_eq
#print axioms BGT.Gap.Power.Rotations.Sketch.moment_eq
#check BGT.Gap.Power.Rotations.Sketch.moment_length
#print axioms BGT.Gap.Power.Rotations.Sketch.moment_length
#check BGT.Gap.Power.Rotations.Sketch.moment_psd
#print axioms BGT.Gap.Power.Rotations.Sketch.moment_psd
#check BGT.Gap.Power.Rotations.Sketch.moment_test
#print axioms BGT.Gap.Power.Rotations.Sketch.moment_test
#check BGT.Gap.Power.Rotations.Sketch.residual_upper
#print axioms BGT.Gap.Power.Rotations.Sketch.residual_upper
#check BGT.Gap.Power.Rotations.Sketch.exp_half_bound
#print axioms BGT.Gap.Power.Rotations.Sketch.exp_half_bound
#check BGT.Gap.Power.Rotations.Sketch.exp_tiny
#print axioms BGT.Gap.Power.Rotations.Sketch.exp_tiny
#check BGT.Gap.Power.Rotations.Sketch.temp_change
#print axioms BGT.Gap.Power.Rotations.Sketch.temp_change
#check BGT.Gap.Power.Rotations.Sketch.temp_dim
#print axioms BGT.Gap.Power.Rotations.Sketch.temp_dim
#check BGT.Gap.Power.Rotations.Sketch.temp_fee
#print axioms BGT.Gap.Power.Rotations.Sketch.temp_fee
#check BGT.Gap.Power.Rotations.Sketch.temp_le
#print axioms BGT.Gap.Power.Rotations.Sketch.temp_le
#check BGT.Gap.Power.Rotations.Sketch.temp_one
#print axioms BGT.Gap.Power.Rotations.Sketch.temp_one
#check BGT.Gap.Power.Rotations.Sketch.temp_pos
#print axioms BGT.Gap.Power.Rotations.Sketch.temp_pos
#check BGT.Gap.Power.Rotations.Sketch.dyad_close
#print axioms BGT.Gap.Power.Rotations.Sketch.dyad_close
#check BGT.Gap.Power.Rotations.Sketch.image_close
#print axioms BGT.Gap.Power.Rotations.Sketch.image_close
#check BGT.Gap.Power.Rotations.Sketch.utility_abs
#print axioms BGT.Gap.Power.Rotations.Sketch.utility_abs
#check BGT.Gap.Power.Rotations.Sketch.utility_move
#print axioms BGT.Gap.Power.Rotations.Sketch.utility_move
#check BGT.Gap.Power.Rotations.Sketch.WeakLaw.field_shift
#print axioms BGT.Gap.Power.Rotations.Sketch.WeakLaw.field_shift
#check BGT.Gap.Power.Rotations.Sketch.slack_delta
#print axioms BGT.Gap.Power.Rotations.Sketch.slack_delta
#check BGT.Gap.Power.Rotations.Sketch.tilted_observable
#print axioms BGT.Gap.Power.Rotations.Sketch.tilted_observable
#check BGT.Gap.Power.Rotations.Sketch.utility_rot
#print axioms BGT.Gap.Power.Rotations.Sketch.utility_rot
#check BGT.Gap.Power.Rotations.Sketch.WeakLaw.interim_shift
#print axioms BGT.Gap.Power.Rotations.Sketch.WeakLaw.interim_shift
#check BGT.Gap.Power.Rotations.Sketch.WeakLaw.mixture_shift
#print axioms BGT.Gap.Power.Rotations.Sketch.WeakLaw.mixture_shift
#check BGT.Gap.Power.Rotations.Sketch.average_motion
#print axioms BGT.Gap.Power.Rotations.Sketch.average_motion
#check BGT.Gap.Power.Rotations.Sketch.rotate_average
#print axioms BGT.Gap.Power.Rotations.Sketch.rotate_average
#check BGT.Gap.Power.Rotations.Sketch.rotate_gaussian
#print axioms BGT.Gap.Power.Rotations.Sketch.rotate_gaussian
#check BGT.Gap.Power.Rotations.Sketch.moment_fixed
#print axioms BGT.Gap.Power.Rotations.Sketch.moment_fixed
#check BGT.Gap.Power.Rotations.Sketch.slow_penalty
#print axioms BGT.Gap.Power.Rotations.Sketch.slow_penalty
#check BGT.Gap.Power.Rotations.Sketch.weak_capture_cost
#print axioms BGT.Gap.Power.Rotations.Sketch.weak_capture_cost
#check BGT.Gap.Power.Rotations.Sketch.weak_capture_large
#print axioms BGT.Gap.Power.Rotations.Sketch.weak_capture_large
#check BGT.Gap.Power.Rotations.Sketch.weak_capture_small
#print axioms BGT.Gap.Power.Rotations.Sketch.weak_capture_small
#check BGT.Gap.Power.Rotations.Sketch.weak_space
#print axioms BGT.Gap.Power.Rotations.Sketch.weak_space
#check BGT.Gap.Power.Rotations.Sketch.WeakFamily.dim
#print axioms BGT.Gap.Power.Rotations.Sketch.WeakFamily.dim
#check BGT.Gap.Power.Rotations.Sketch.WeakFamily.large_rigid
#print axioms BGT.Gap.Power.Rotations.Sketch.WeakFamily.large_rigid
#check BGT.Gap.Power.Rotations.Sketch.median_gap
#print axioms BGT.Gap.Power.Rotations.Sketch.median_gap
#check BGT.Gap.Power.Rotations.Sketch.median_width
#print axioms BGT.Gap.Power.Rotations.Sketch.median_width
#check BGT.Gap.Power.Rotations.Sketch.few_large
#print axioms BGT.Gap.Power.Rotations.Sketch.few_large
#check BGT.Gap.Power.Rotations.Sketch.meanSq_int
#print axioms BGT.Gap.Power.Rotations.Sketch.meanSq_int
#check BGT.Gap.Power.Rotations.Sketch.projected_cont
#print axioms BGT.Gap.Power.Rotations.Sketch.projected_cont
#check BGT.Gap.Power.Rotations.Sketch.projected_le
#print axioms BGT.Gap.Power.Rotations.Sketch.projected_le
#check BGT.Gap.Power.Rotations.Sketch.projected_rot
#print axioms BGT.Gap.Power.Rotations.Sketch.projected_rot
#check BGT.Gap.Power.Rotations.Sketch.single_obstruction
#print axioms BGT.Gap.Power.Rotations.Sketch.single_obstruction
#check BGT.Gap.Power.Rotations.Sketch.meanSq_le
#print axioms BGT.Gap.Power.Rotations.Sketch.meanSq_le
#check BGT.Gap.Power.Rotations.Sketch.moment_project
#print axioms BGT.Gap.Power.Rotations.Sketch.moment_project
#check BGT.Gap.Power.Rotations.Sketch.projected_trace
#print axioms BGT.Gap.Power.Rotations.Sketch.projected_trace
#check BGT.Gap.Power.Rotations.Sketch.ScalarOn.center
#print axioms BGT.Gap.Power.Rotations.Sketch.ScalarOn.center
#check BGT.Gap.Power.Rotations.Sketch.deviation_mean
#print axioms BGT.Gap.Power.Rotations.Sketch.deviation_mean
#check BGT.Gap.Power.Rotations.Sketch.positive_exp_le
#print axioms BGT.Gap.Power.Rotations.Sketch.positive_exp_le
#check BGT.Gap.Power.Rotations.Sketch.shift_weight
#print axioms BGT.Gap.Power.Rotations.Sketch.shift_weight
#check BGT.Gap.Power.Rotations.Sketch.one_shift_int
#print axioms BGT.Gap.Power.Rotations.Sketch.one_shift_int
#check BGT.Gap.Power.Rotations.Sketch.spreadAt_int
#print axioms BGT.Gap.Power.Rotations.Sketch.spreadAt_int
#check BGT.Gap.Power.Rotations.Sketch.add_int
#print axioms BGT.Gap.Power.Rotations.Sketch.add_int
#check BGT.Gap.Power.Rotations.Sketch.scale_increase
#print axioms BGT.Gap.Power.Rotations.Sketch.scale_increase
#check BGT.Gap.Power.Rotations.Sketch.scale_int
#print axioms BGT.Gap.Power.Rotations.Sketch.scale_int
#check BGT.Gap.Power.Rotations.Sketch.clip_deficit
#print axioms BGT.Gap.Power.Rotations.Sketch.clip_deficit
#check BGT.Gap.Power.Rotations.Sketch.covariance_margin
#print axioms BGT.Gap.Power.Rotations.Sketch.covariance_margin
#check BGT.Gap.Power.Rotations.Sketch.deficit_budget
#print axioms BGT.Gap.Power.Rotations.Sketch.deficit_budget
#check BGT.Gap.Power.Rotations.Sketch.away_skew
#print axioms BGT.Gap.Power.Rotations.Sketch.away_skew
#check BGT.Gap.Power.Rotations.Sketch.probe_add
#print axioms BGT.Gap.Power.Rotations.Sketch.probe_add
#check BGT.Gap.Power.Rotations.Sketch.probe_int
#print axioms BGT.Gap.Power.Rotations.Sketch.probe_int
#check BGT.Gap.Power.Rotations.Sketch.probe_le
#print axioms BGT.Gap.Power.Rotations.Sketch.probe_le
#check BGT.Gap.Power.Rotations.Sketch.probe_point
#print axioms BGT.Gap.Power.Rotations.Sketch.probe_point
#check BGT.Gap.Power.Rotations.Sketch.probe_smul
#print axioms BGT.Gap.Power.Rotations.Sketch.probe_smul
#check BGT.Gap.Power.Rotations.Sketch.probe_clip_point
#print axioms BGT.Gap.Power.Rotations.Sketch.probe_clip_point
#check BGT.Gap.Power.Rotations.Sketch.clip_room
#print axioms BGT.Gap.Power.Rotations.Sketch.clip_room
#check BGT.Gap.Power.Rotations.Sketch.invPower_one
#print axioms BGT.Gap.Power.Rotations.Sketch.invPower_one
#check BGT.Gap.Power.Rotations.Sketch.invPower_pow
#print axioms BGT.Gap.Power.Rotations.Sketch.invPower_pow
#check BGT.Gap.Power.Rotations.Sketch.power_inv_bound
#print axioms BGT.Gap.Power.Rotations.Sketch.power_inv_bound
#check BGT.Gap.Power.Rotations.Sketch.power_inv_gain
#print axioms BGT.Gap.Power.Rotations.Sketch.power_inv_gain
#check BGT.Gap.Power.Rotations.Sketch.power_pow
#print axioms BGT.Gap.Power.Rotations.Sketch.power_pow
#check BGT.Gap.Power.Rotations.Sketch.skew_scale
#print axioms BGT.Gap.Power.Rotations.Sketch.skew_scale
#check BGT.Gap.Power.Rotations.Sketch.transverse_scalar_small
#print axioms BGT.Gap.Power.Rotations.Sketch.transverse_scalar_small
#check BGT.Gap.Power.Rotations.Sketch.transverse_skew_small
#print axioms BGT.Gap.Power.Rotations.Sketch.transverse_skew_small
#check BGT.Gap.Power.Rotations.Sketch.map_four_int
#print axioms BGT.Gap.Power.Rotations.Sketch.map_four_int
#check BGT.Gap.Power.Rotations.Sketch.vec_adjoint
#print axioms BGT.Gap.Power.Rotations.Sketch.vec_adjoint
#check BGT.Gap.Power.Rotations.Sketch.vec_left_contraction
#print axioms BGT.Gap.Power.Rotations.Sketch.vec_left_contraction
#check BGT.Gap.Power.Rotations.Sketch.vec_right_contraction
#print axioms BGT.Gap.Power.Rotations.Sketch.vec_right_contraction
#check BGT.Gap.Power.Rotations.Sketch.wick_two_le
#print axioms BGT.Gap.Power.Rotations.Sketch.wick_two_le
#check BGT.Gap.Power.Rotations.Sketch.probe_complement
#print axioms BGT.Gap.Power.Rotations.Sketch.probe_complement
#check BGT.Gap.Power.Rotations.Sketch.probe_switch
#print axioms BGT.Gap.Power.Rotations.Sketch.probe_switch
#check BGT.Gap.Power.Rotations.Sketch.Selected.probe_tiny
#print axioms BGT.Gap.Power.Rotations.Sketch.Selected.probe_tiny
#check BGT.Gap.Power.Rotations.Sketch.compress_loss
#print axioms BGT.Gap.Power.Rotations.Sketch.compress_loss
#check BGT.Gap.Power.Rotations.Sketch.half_vec
#print axioms BGT.Gap.Power.Rotations.Sketch.half_vec
#check BGT.Gap.Power.Rotations.Sketch.vec_neg
#print axioms BGT.Gap.Power.Rotations.Sketch.vec_neg
#check BGT.Gap.Power.Rotations.Sketch.probe_room
#print axioms BGT.Gap.Power.Rotations.Sketch.probe_room
#check BGT.Gap.Power.Rotations.Sketch.probe_vec_cut
#print axioms BGT.Gap.Power.Rotations.Sketch.probe_vec_cut
#check BGT.Gap.Power.Rotations.Sketch.probe_vec_tiny
#print axioms BGT.Gap.Power.Rotations.Sketch.probe_vec_tiny
#check BGT.Gap.Power.Rotations.Sketch.late_gap
#print axioms BGT.Gap.Power.Rotations.Sketch.late_gap
#check BGT.Gap.Power.Rotations.Sketch.mixed_int
#print axioms BGT.Gap.Power.Rotations.Sketch.mixed_int
#check BGT.Gap.Power.Rotations.Sketch.tandem_cont
#print axioms BGT.Gap.Power.Rotations.Sketch.tandem_cont
#check BGT.Gap.Power.Rotations.Sketch.tandem_le
#print axioms BGT.Gap.Power.Rotations.Sketch.tandem_le
#check BGT.Gap.Power.Rotations.Sketch.dyad_sub_bound
#print axioms BGT.Gap.Power.Rotations.Sketch.dyad_sub_bound
#check BGT.Gap.Power.Rotations.Sketch.mixed_move
#print axioms BGT.Gap.Power.Rotations.Sketch.mixed_move
#check BGT.Gap.Power.Rotations.Sketch.mixed_at
#print axioms BGT.Gap.Power.Rotations.Sketch.mixed_at
#check BGT.Gap.Power.Rotations.Sketch.mixed_budget
#print axioms BGT.Gap.Power.Rotations.Sketch.mixed_budget
#check BGT.Gap.Power.Rotations.Sketch.mixed_cut_error
#print axioms BGT.Gap.Power.Rotations.Sketch.mixed_cut_error
#check BGT.Gap.Power.Rotations.Sketch.mixed_margin
#print axioms BGT.Gap.Power.Rotations.Sketch.mixed_margin
#check BGT.Gap.Power.Rotations.Sketch.mixed_record_fits
#print axioms BGT.Gap.Power.Rotations.Sketch.mixed_record_fits
#check BGT.Gap.Power.Rotations.Sketch.mixed_threshold
#print axioms BGT.Gap.Power.Rotations.Sketch.mixed_threshold
#check BGT.Gap.Power.Rotations.Sketch.mat_adRot
#print axioms BGT.Gap.Power.Rotations.Sketch.mat_adRot
#check BGT.Gap.Power.Rotations.Sketch.dim_discount
#print axioms BGT.Gap.Power.Rotations.Sketch.dim_discount
#check BGT.Gap.Power.Rotations.Sketch.matrix_size_budget
#print axioms BGT.Gap.Power.Rotations.Sketch.matrix_size_budget
#check BGT.Gap.Power.Rotations.Sketch.sample_rank_budget
#print axioms BGT.Gap.Power.Rotations.Sketch.sample_rank_budget
#check BGT.Gap.Power.Rotations.Sketch.motion_slack
#print axioms BGT.Gap.Power.Rotations.Sketch.motion_slack
#check BGT.Gap.Power.Rotations.Sketch.unrecorded_norm
#print axioms BGT.Gap.Power.Rotations.Sketch.unrecorded_norm
#check BGT.Gap.Power.Rotations.Sketch.control_budget
#print axioms BGT.Gap.Power.Rotations.Sketch.control_budget
#check BGT.Gap.Power.Rotations.Sketch.relative_record
#print axioms BGT.Gap.Power.Rotations.Sketch.relative_record
#check BGT.Gap.Power.level_start_eq
#print axioms BGT.Gap.Power.level_start_eq
#check BGT.Gap.Power.level_start_exists
#print axioms BGT.Gap.Power.level_start_exists
#check BGT.Gap.Power.Rotations.Sketch.exponential_pad
#print axioms BGT.Gap.Power.Rotations.Sketch.exponential_pad
#check BGT.Gap.Power.Rotations.Sketch.probe_tail
#print axioms BGT.Gap.Power.Rotations.Sketch.probe_tail
#check BGT.Gap.Power.Rotations.Sketch.row_integrable
#print axioms BGT.Gap.Power.Rotations.Sketch.row_integrable
#check BGT.Gap.Power.Rotations.Sketch.row_mean
#print axioms BGT.Gap.Power.Rotations.Sketch.row_mean
#check BGT.Gap.Power.Rotations.Sketch.row_tail
#print axioms BGT.Gap.Power.Rotations.Sketch.row_tail
#check BGT.Gap.Power.Rotations.Sketch.tail_product
#print axioms BGT.Gap.Power.Rotations.Sketch.tail_product
#check BGT.Gap.Power.Rotations.Sketch.capped_integrable
#print axioms BGT.Gap.Power.Rotations.Sketch.capped_integrable
#check BGT.Gap.Power.Rotations.Sketch.capped_pos
#print axioms BGT.Gap.Power.Rotations.Sketch.capped_pos
#check BGT.Gap.Power.Rotations.Sketch.radial_recover
#print axioms BGT.Gap.Power.Rotations.Sketch.radial_recover
#check BGT.Gap.Power.Rotations.Sketch.WeakLaw.boost_rot
#print axioms BGT.Gap.Power.Rotations.Sketch.WeakLaw.boost_rot
#check BGT.Gap.Power.Rotations.Sketch.boost_cont
#print axioms BGT.Gap.Power.Rotations.Sketch.boost_cont
#check BGT.Gap.Power.Rotations.Sketch.boost_le
#print axioms BGT.Gap.Power.Rotations.Sketch.boost_le
#check BGT.Gap.Power.Rotations.Sketch.boost_move
#print axioms BGT.Gap.Power.Rotations.Sketch.boost_move
#check BGT.Gap.Power.Rotations.Sketch.boost_scale
#print axioms BGT.Gap.Power.Rotations.Sketch.boost_scale
#check BGT.Gap.Power.Rotations.Sketch.boost_transverse_move
#print axioms BGT.Gap.Power.Rotations.Sketch.boost_transverse_move
#check BGT.Gap.Power.Rotations.Sketch.MedianCut.removed_other
#print axioms BGT.Gap.Power.Rotations.Sketch.MedianCut.removed_other
#check BGT.Gap.Power.Rotations.Sketch.WeakFamily.boost_cut
#print axioms BGT.Gap.Power.Rotations.Sketch.WeakFamily.boost_cut
#check BGT.Gap.Power.Rotations.Sketch.boost_projected
#print axioms BGT.Gap.Power.Rotations.Sketch.boost_projected
#check BGT.Gap.Power.Rotations.Sketch.capped_negligible
#print axioms BGT.Gap.Power.Rotations.Sketch.capped_negligible
#check BGT.Gap.Power.Rotations.Sketch.boost_probe
#print axioms BGT.Gap.Power.Rotations.Sketch.boost_probe
#check BGT.Gap.Power.Rotations.Sketch.probe_vec
#print axioms BGT.Gap.Power.Rotations.Sketch.probe_vec
#check BGT.Gap.Power.Rotations.Sketch.twin_fraction
#print axioms BGT.Gap.Power.Rotations.Sketch.twin_fraction
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.dividend_factor
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.dividend_factor
#check BGT.Gap.Power.Rotations.Sketch.base_exists
#print axioms BGT.Gap.Power.Rotations.Sketch.base_exists
#check BGT.Gap.Power.Rotations.Sketch.cutoff_exists
#print axioms BGT.Gap.Power.Rotations.Sketch.cutoff_exists
#check BGT.Gap.Power.Rotations.Sketch.divisorBase_start
#print axioms BGT.Gap.Power.Rotations.Sketch.divisorBase_start
#check BGT.Gap.Power.Rotations.Sketch.primeCutoff_eq
#print axioms BGT.Gap.Power.Rotations.Sketch.primeCutoff_eq
#check BGT.Gap.Power.startParam_large
#print axioms BGT.Gap.Power.startParam_large
#check BGT.Gap.Power.Rotations.Sketch.NearComm.child
#print axioms BGT.Gap.Power.Rotations.Sketch.NearComm.child
#check BGT.Gap.Power.Rotations.Sketch.SmallCross.corner_mul
#print axioms BGT.Gap.Power.Rotations.Sketch.SmallCross.corner_mul
#check BGT.Gap.Power.Rotations.Sketch.SmallCross.flip
#print axioms BGT.Gap.Power.Rotations.Sketch.SmallCross.flip
#check BGT.Gap.Power.Rotations.Sketch.SmallCross.other
#print axioms BGT.Gap.Power.Rotations.Sketch.SmallCross.other
#check BGT.Gap.Power.Rotations.Sketch.SmallCross.part
#print axioms BGT.Gap.Power.Rotations.Sketch.SmallCross.part
#check BGT.Gap.Power.Rotations.Sketch.difference_gram_comm
#print axioms BGT.Gap.Power.Rotations.Sketch.difference_gram_comm
#check BGT.Gap.Power.Rotations.Sketch.scalar_gram_diameter
#print axioms BGT.Gap.Power.Rotations.Sketch.scalar_gram_diameter
#check BGT.Gap.Power.Rotations.Sketch.scalar_gram_unit
#print axioms BGT.Gap.Power.Rotations.Sketch.scalar_gram_unit
#check BGT.Gap.Power.Rotations.Sketch.SmallCross.corner_comm
#print axioms BGT.Gap.Power.Rotations.Sketch.SmallCross.corner_comm
#check BGT.Gap.Power.Rotations.Sketch.SmallCross.corner_product
#print axioms BGT.Gap.Power.Rotations.Sketch.SmallCross.corner_product
#check BGT.Gap.Power.Rotations.Sketch.corner_dist
#print axioms BGT.Gap.Power.Rotations.Sketch.corner_dist
#check BGT.Gap.Power.Rotations.Sketch.SmallCross.follows
#print axioms BGT.Gap.Power.Rotations.Sketch.SmallCross.follows
#check BGT.Gap.Power.Rotations.Sketch.SmallCross.polar_part
#print axioms BGT.Gap.Power.Rotations.Sketch.SmallCross.polar_part
#check BGT.Gap.Power.Rotations.Sketch.rigid_price
#print axioms BGT.Gap.Power.Rotations.Sketch.rigid_price
#check BGT.Gap.Power.Rotations.Sketch.rigid_distance
#print axioms BGT.Gap.Power.Rotations.Sketch.rigid_distance
#check BGT.Gap.Power.Rotations.Sketch.abel_cost_bound
#print axioms BGT.Gap.Power.Rotations.Sketch.abel_cost_bound
#check BGT.Gap.Power.Rotations.Sketch.orbit_one
#print axioms BGT.Gap.Power.Rotations.Sketch.orbit_one
#check BGT.Gap.Power.Rotations.Sketch.orbit_sub
#print axioms BGT.Gap.Power.Rotations.Sketch.orbit_sub
#check BGT.Gap.Power.Rotations.Sketch.orbit_word
#print axioms BGT.Gap.Power.Rotations.Sketch.orbit_word
#check BGT.Gap.Power.Rotations.Sketch.rel_one
#print axioms BGT.Gap.Power.Rotations.Sketch.rel_one
#check BGT.Gap.Power.Rotations.Sketch.rel_pair
#print axioms BGT.Gap.Power.Rotations.Sketch.rel_pair
#check BGT.Gap.Power.Rotations.Sketch.rel_sub
#print axioms BGT.Gap.Power.Rotations.Sketch.rel_sub
#check BGT.Gap.Power.Rotations.Sketch.ambient_volume
#print axioms BGT.Gap.Power.Rotations.Sketch.ambient_volume
#check BGT.Gap.Power.Rotations.Sketch.ProbeCost.start
#print axioms BGT.Gap.Power.Rotations.Sketch.ProbeCost.start
#check BGT.Gap.Power.Rotations.Sketch.Tight.single
#print axioms BGT.Gap.Power.Rotations.Sketch.Tight.single
#check BGT.Gap.Power.Rotations.Sketch.Actions.bracket
#print axioms BGT.Gap.Power.Rotations.Sketch.Actions.bracket
#check BGT.Gap.Power.Rotations.Sketch.Actions.conj
#print axioms BGT.Gap.Power.Rotations.Sketch.Actions.conj
#check BGT.Gap.Power.Rotations.Sketch.Actions.inv
#print axioms BGT.Gap.Power.Rotations.Sketch.Actions.inv
#check BGT.Gap.Power.Rotations.Sketch.Actions.nearby
#print axioms BGT.Gap.Power.Rotations.Sketch.Actions.nearby
#check BGT.Gap.Power.Rotations.Sketch.Actions.invariant
#print axioms BGT.Gap.Power.Rotations.Sketch.Actions.invariant
#check BGT.Gap.Power.Rotations.Sketch.Actions.quad
#print axioms BGT.Gap.Power.Rotations.Sketch.Actions.quad
#check BGT.Gap.Power.Rotations.Sketch.Actions.short
#print axioms BGT.Gap.Power.Rotations.Sketch.Actions.short
#check BGT.Gap.Power.Rotations.Sketch.Actions.sum
#print axioms BGT.Gap.Power.Rotations.Sketch.Actions.sum
#check BGT.Gap.Power.Rotations.Sketch.Actions.zero
#print axioms BGT.Gap.Power.Rotations.Sketch.Actions.zero
#check BGT.Gap.Power.Rotations.Sketch.Motion.mono
#print axioms BGT.Gap.Power.Rotations.Sketch.Motion.mono
#check BGT.Gap.Power.Rotations.Sketch.Actions.decay
#print axioms BGT.Gap.Power.Rotations.Sketch.Actions.decay
#check BGT.Gap.Power.Rotations.Sketch.Actions.word
#print axioms BGT.Gap.Power.Rotations.Sketch.Actions.word
#check BGT.Gap.Power.Rotations.Sketch.closed_word
#print axioms BGT.Gap.Power.Rotations.Sketch.closed_word
#check BGT.Gap.Power.Rotations.Sketch.motion_next
#print axioms BGT.Gap.Power.Rotations.Sketch.motion_next
#check BGT.Gap.Power.Rotations.Sketch.ce.bracket_mul
#print axioms BGT.Gap.Power.Rotations.Sketch.ce.bracket_mul
#check BGT.Gap.Power.Rotations.Sketch.ce.conj
#print axioms BGT.Gap.Power.Rotations.Sketch.ce.conj
#check BGT.Gap.Power.Rotations.Sketch.ce.move
#print axioms BGT.Gap.Power.Rotations.Sketch.ce.move
#check BGT.Gap.Power.Rotations.Sketch.ce.nested
#print axioms BGT.Gap.Power.Rotations.Sketch.ce.nested
#check BGT.Gap.Power.Rotations.Sketch.ud.bracket_shift
#print axioms BGT.Gap.Power.Rotations.Sketch.ud.bracket_shift
#check BGT.Gap.Power.Rotations.Sketch.local_budget
#print axioms BGT.Gap.Power.Rotations.Sketch.local_budget
#check BGT.Gap.Power.Rotations.Sketch.local_last_bound
#print axioms BGT.Gap.Power.Rotations.Sketch.local_last_bound
#check BGT.Gap.Power.Rotations.Sketch.local_meta_bound
#print axioms BGT.Gap.Power.Rotations.Sketch.local_meta_bound
#check BGT.Gap.Power.Rotations.Sketch.ce.central
#print axioms BGT.Gap.Power.Rotations.Sketch.ce.central
#check BGT.Gap.Power.Rotations.Sketch.sym_word_conj
#print axioms BGT.Gap.Power.Rotations.Sketch.sym_word_conj
#check BGT.Gap.Power.Rotations.Sketch.sym_word_inv
#print axioms BGT.Gap.Power.Rotations.Sketch.sym_word_inv
#check BGT.Gap.Power.Rotations.Sketch.sym_word_mul
#print axioms BGT.Gap.Power.Rotations.Sketch.sym_word_mul
#check BGT.Gap.Power.Rotations.Sketch.sym_word_pre
#print axioms BGT.Gap.Power.Rotations.Sketch.sym_word_pre
#check BGT.Gap.Power.Rotations.Sketch.Shrink.trans
#print axioms BGT.Gap.Power.Rotations.Sketch.Shrink.trans
#check BGT.Gap.Power.Rotations.Sketch.Tight.sub
#print axioms BGT.Gap.Power.Rotations.Sketch.Tight.sub
#check BGT.Gap.Power.Rotations.Sketch.shrink_cost
#print axioms BGT.Gap.Power.Rotations.Sketch.shrink_cost
#check BGT.Gap.Power.Rotations.Sketch.shrink_many
#print axioms BGT.Gap.Power.Rotations.Sketch.shrink_many
#check BGT.Gap.Power.Rotations.Sketch.all_chunks
#print axioms BGT.Gap.Power.Rotations.Sketch.all_chunks
#check BGT.Gap.Power.Rotations.Sketch.FineCells.bridge
#print axioms BGT.Gap.Power.Rotations.Sketch.FineCells.bridge
#check BGT.Gap.Power.Rotations.Sketch.FineCells.raise
#print axioms BGT.Gap.Power.Rotations.Sketch.FineCells.raise
#check BGT.Gap.Power.Rotations.Sketch.Cluster.motion
#print axioms BGT.Gap.Power.Rotations.Sketch.Cluster.motion
#check BGT.Gap.Power.Rotations.Sketch.Shadow.cell
#print axioms BGT.Gap.Power.Rotations.Sketch.Shadow.cell
#check BGT.Gap.Power.Rotations.Sketch.cluster_many
#print axioms BGT.Gap.Power.Rotations.Sketch.cluster_many
#check BGT.Gap.Power.Rotations.Sketch.chunk_coarse
#print axioms BGT.Gap.Power.Rotations.Sketch.chunk_coarse
#check BGT.Gap.Power.Rotations.Sketch.sym_subset
#print axioms BGT.Gap.Power.Rotations.Sketch.sym_subset
#check BGT.Gap.Power.Rotations.Sketch.Shadow.sub
#print axioms BGT.Gap.Power.Rotations.Sketch.Shadow.sub
#check BGT.Gap.Power.Rotations.Sketch.chunk_descend
#print axioms BGT.Gap.Power.Rotations.Sketch.chunk_descend
#check BGT.Gap.Power.Rotations.Sketch.nearby_powers
#print axioms BGT.Gap.Power.Rotations.Sketch.nearby_powers
#check BGT.Gap.Power.Rotations.Sketch.all_small_chunks
#print axioms BGT.Gap.Power.Rotations.Sketch.all_small_chunks
#check BGT.Gap.Power.Rotations.Sketch.Actions.lift_one
#print axioms BGT.Gap.Power.Rotations.Sketch.Actions.lift_one
#check BGT.Gap.Power.Rotations.Sketch.Actions.lift_word
#print axioms BGT.Gap.Power.Rotations.Sketch.Actions.lift_word
#check BGT.Gap.Power.Rotations.Sketch.sym_in
#print axioms BGT.Gap.Power.Rotations.Sketch.sym_in
#check BGT.Gap.Power.Rotations.Sketch.sym_small
#print axioms BGT.Gap.Power.Rotations.Sketch.sym_small
#check BGT.Gap.Power.Rotations.Sketch.CentralGap.words
#print axioms BGT.Gap.Power.Rotations.Sketch.CentralGap.words
#check BGT.Gap.Power.Rotations.Sketch.cluster_transfer
#print axioms BGT.Gap.Power.Rotations.Sketch.cluster_transfer
#check BGT.Gap.Power.Rotations.Sketch.chunk_loop
#print axioms BGT.Gap.Power.Rotations.Sketch.chunk_loop
#check BGT.Gap.Power.Rotations.Sketch.reduce_cover
#print axioms BGT.Gap.Power.Rotations.Sketch.reduce_cover
#check BGT.Gap.Power.Rotations.Sketch.chunk_volume
#print axioms BGT.Gap.Power.Rotations.Sketch.chunk_volume
#check BGT.Gap.Power.Rotations.Sketch.chunk_window
#print axioms BGT.Gap.Power.Rotations.Sketch.chunk_window
#check BGT.Gap.Power.Rotations.Sketch.ProbeCost.count
#print axioms BGT.Gap.Power.Rotations.Sketch.ProbeCost.count
#check BGT.Gap.Power.Rotations.Sketch.CentralGap.upgrade
#print axioms BGT.Gap.Power.Rotations.Sketch.CentralGap.upgrade
#check BGT.Gap.Power.Rotations.Sketch.ProbeCost.down
#print axioms BGT.Gap.Power.Rotations.Sketch.ProbeCost.down
#check BGT.Gap.Power.Rotations.Sketch.local_accumulate
#print axioms BGT.Gap.Power.Rotations.Sketch.local_accumulate
#check BGT.Gap.Power.Rotations.Sketch.local_meta_small
#print axioms BGT.Gap.Power.Rotations.Sketch.local_meta_small
#check BGT.Gap.Power.Rotations.Sketch.ce.bracket_pair
#print axioms BGT.Gap.Power.Rotations.Sketch.ce.bracket_pair
#check BGT.Gap.Power.Rotations.Sketch.ce.bracket_word
#print axioms BGT.Gap.Power.Rotations.Sketch.ce.bracket_word
#check BGT.Gap.Power.Rotations.Sketch.ce.swap
#print axioms BGT.Gap.Power.Rotations.Sketch.ce.swap
#check BGT.Gap.Power.Rotations.Sketch.local_cost_gain
#print axioms BGT.Gap.Power.Rotations.Sketch.local_cost_gain
#check BGT.Gap.Power.Rotations.Sketch.local_power_size
#print axioms BGT.Gap.Power.Rotations.Sketch.local_power_size
#check BGT.Gap.Power.Rotations.Sketch.local_probe_size
#print axioms BGT.Gap.Power.Rotations.Sketch.local_probe_size
#check BGT.Gap.Power.Rotations.Sketch.local_inputs
#print axioms BGT.Gap.Power.Rotations.Sketch.local_inputs
#check BGT.Gap.Power.Rotations.Sketch.local_endpoint
#print axioms BGT.Gap.Power.Rotations.Sketch.local_endpoint
#check BGT.Gap.Power.Rotations.Sketch.local_wage
#print axioms BGT.Gap.Power.Rotations.Sketch.local_wage
#check BGT.Gap.Power.Rotations.Sketch.local_windows
#print axioms BGT.Gap.Power.Rotations.Sketch.local_windows
#check BGT.Gap.Power.Rotations.Sketch.local_word_count
#print axioms BGT.Gap.Power.Rotations.Sketch.local_word_count
#check BGT.Gap.Power.Rotations.Sketch.local_word_price
#print axioms BGT.Gap.Power.Rotations.Sketch.local_word_price
#check BGT.Gap.Power.Rotations.Sketch.wordEps_dbl
#print axioms BGT.Gap.Power.Rotations.Sketch.wordEps_dbl
#check BGT.Gap.Power.Rotations.Sketch.wordEps_fit
#print axioms BGT.Gap.Power.Rotations.Sketch.wordEps_fit
#check BGT.Gap.Power.Rotations.Sketch.wordEps_mono
#print axioms BGT.Gap.Power.Rotations.Sketch.wordEps_mono
#check BGT.Gap.Power.Rotations.Sketch.wordEps_mul
#print axioms BGT.Gap.Power.Rotations.Sketch.wordEps_mul
#check BGT.Gap.Power.Rotations.Sketch.wordEps_pos
#print axioms BGT.Gap.Power.Rotations.Sketch.wordEps_pos
#check BGT.Gap.Power.Rotations.Sketch.divisorBase_log
#print axioms BGT.Gap.Power.Rotations.Sketch.divisorBase_log
#check BGT.Gap.Power.Rotations.Sketch.divisorBase_three
#print axioms BGT.Gap.Power.Rotations.Sketch.divisorBase_three
#check BGT.Gap.Power.Rotations.Sketch.primeCutoff_large
#print axioms BGT.Gap.Power.Rotations.Sketch.primeCutoff_large
#check BGT.Gap.Power.Rotations.Sketch.Centered.last
#print axioms BGT.Gap.Power.Rotations.Sketch.Centered.last
#check BGT.Gap.Power.Rotations.Sketch.ProbeCost.descent
#print axioms BGT.Gap.Power.Rotations.Sketch.ProbeCost.descent
#check BGT.Gap.Power.Rotations.Sketch.local_ceil
#print axioms BGT.Gap.Power.Rotations.Sketch.local_ceil
#check BGT.Gap.Power.Rotations.Sketch.local_charge
#print axioms BGT.Gap.Power.Rotations.Sketch.local_charge
#check BGT.Gap.Power.Rotations.Sketch.local_step
#print axioms BGT.Gap.Power.Rotations.Sketch.local_step
#check BGT.Gap.Power.Rotations.Sketch.OrbitDecay.step
#print axioms BGT.Gap.Power.Rotations.Sketch.OrbitDecay.step
#check BGT.Gap.Power.Rotations.Sketch.level_mono
#print axioms BGT.Gap.Power.Rotations.Sketch.level_mono
#check BGT.Gap.Power.Rotations.Sketch.level_one
#print axioms BGT.Gap.Power.Rotations.Sketch.level_one
#check BGT.Gap.Power.Rotations.Sketch.level_orbit
#print axioms BGT.Gap.Power.Rotations.Sketch.level_orbit
#check BGT.Gap.Power.Rotations.Sketch.choose_local_log
#print axioms BGT.Gap.Power.Rotations.Sketch.choose_local_log
#check BGT.Gap.Power.Rotations.Sketch.local_log_small
#print axioms BGT.Gap.Power.Rotations.Sketch.local_log_small
#check BGT.Gap.Power.Rotations.Sketch.log_lower_slope
#print axioms BGT.Gap.Power.Rotations.Sketch.log_lower_slope
#check BGT.Gap.Power.Rotations.Sketch.PrefixGap.append
#print axioms BGT.Gap.Power.Rotations.Sketch.PrefixGap.append
#check BGT.Gap.Power.Rotations.Sketch.PrefixGap.shift
#print axioms BGT.Gap.Power.Rotations.Sketch.PrefixGap.shift
#check BGT.Gap.Power.Rotations.Sketch.ud.tail
#print axioms BGT.Gap.Power.Rotations.Sketch.ud.tail
#check BGT.Gap.Power.Rotations.Sketch.PrefixGap.far
#print axioms BGT.Gap.Power.Rotations.Sketch.PrefixGap.far
#check BGT.Gap.Power.Rotations.Sketch.mark_price
#print axioms BGT.Gap.Power.Rotations.Sketch.mark_price
#check BGT.Gap.Power.Rotations.Sketch.shadow_net
#print axioms BGT.Gap.Power.Rotations.Sketch.shadow_net
#check BGT.Gap.Power.Rotations.Sketch.canMark_empty
#print axioms BGT.Gap.Power.Rotations.Sketch.canMark_empty
#check BGT.Gap.Power.Rotations.Sketch.mark_stop
#print axioms BGT.Gap.Power.Rotations.Sketch.mark_stop
#check BGT.Gap.Power.Rotations.Sketch.bracket_charge
#print axioms BGT.Gap.Power.Rotations.Sketch.bracket_charge
#check BGT.Gap.Power.Rotations.Sketch.ce.meta
#print axioms BGT.Gap.Power.Rotations.Sketch.ce.meta
#check BGT.Gap.Power.Rotations.Sketch.word_charge
#print axioms BGT.Gap.Power.Rotations.Sketch.word_charge
#check BGT.Gap.Power.Rotations.Sketch.ce.comm
#print axioms BGT.Gap.Power.Rotations.Sketch.ce.comm
#check BGT.Gap.Power.Rotations.Sketch.ce.inv
#print axioms BGT.Gap.Power.Rotations.Sketch.ce.inv
#check BGT.Gap.Power.Rotations.Sketch.ce.inv_right
#print axioms BGT.Gap.Power.Rotations.Sketch.ce.inv_right
#check BGT.Gap.Power.Rotations.Sketch.ce.mul
#print axioms BGT.Gap.Power.Rotations.Sketch.ce.mul
#check BGT.Gap.Power.Rotations.Sketch.ce.nonneg
#print axioms BGT.Gap.Power.Rotations.Sketch.ce.nonneg
#check BGT.Gap.Power.Rotations.Sketch.ce.op_eq
#print axioms BGT.Gap.Power.Rotations.Sketch.ce.op_eq
#check BGT.Gap.Power.Rotations.Sketch.ce.symm
#print axioms BGT.Gap.Power.Rotations.Sketch.ce.symm
#check BGT.Gap.Power.Rotations.Sketch.ud.inv
#print axioms BGT.Gap.Power.Rotations.Sketch.ud.inv
#check BGT.Gap.Power.Rotations.Sketch.ud.left
#print axioms BGT.Gap.Power.Rotations.Sketch.ud.left
#check BGT.Gap.Power.Rotations.Sketch.ud.nonneg
#print axioms BGT.Gap.Power.Rotations.Sketch.ud.nonneg
#check BGT.Gap.Power.Rotations.Sketch.ud.right
#print axioms BGT.Gap.Power.Rotations.Sketch.ud.right
#check BGT.Gap.Power.Rotations.Sketch.ud.symm
#print axioms BGT.Gap.Power.Rotations.Sketch.ud.symm
#check BGT.Gap.Power.Rotations.Sketch.ud.tri
#print axioms BGT.Gap.Power.Rotations.Sketch.ud.tri
#check BGT.Gap.Power.Rotations.Sketch.large_record
#print axioms BGT.Gap.Power.Rotations.Sketch.large_record
#check BGT.Gap.Power.Rotations.Sketch.ud.net
#print axioms BGT.Gap.Power.Rotations.Sketch.ud.net
#check BGT.Gap.Power.Rotations.Sketch.local_price_fit
#print axioms BGT.Gap.Power.Rotations.Sketch.local_price_fit
#check BGT.Gap.Power.Rotations.Sketch.local_price_reserve
#print axioms BGT.Gap.Power.Rotations.Sketch.local_price_reserve
#check BGT.Gap.Power.Rotations.Sketch.local_price_room
#print axioms BGT.Gap.Power.Rotations.Sketch.local_price_room
#check BGT.Gap.Power.Rotations.Sketch.local_size
#print axioms BGT.Gap.Power.Rotations.Sketch.local_size
#check BGT.Gap.Power.Rotations.Sketch.MetaCost.orbits
#print axioms BGT.Gap.Power.Rotations.Sketch.MetaCost.orbits
#check BGT.Gap.Power.Rotations.Sketch.ProbeCost.to_meta
#print axioms BGT.Gap.Power.Rotations.Sketch.ProbeCost.to_meta
#check BGT.Gap.Power.Rotations.Sketch.local_bracket_length
#print axioms BGT.Gap.Power.Rotations.Sketch.local_bracket_length
#check BGT.Gap.Power.Rotations.Sketch.local_packet
#print axioms BGT.Gap.Power.Rotations.Sketch.local_packet
#check BGT.Gap.Power.Rotations.Sketch.Centered.sub
#print axioms BGT.Gap.Power.Rotations.Sketch.Centered.sub
#check BGT.Gap.Power.Rotations.Sketch.ProbeCost.pass
#print axioms BGT.Gap.Power.Rotations.Sketch.ProbeCost.pass
#check BGT.Gap.Power.Rotations.Sketch.mark_charge
#print axioms BGT.Gap.Power.Rotations.Sketch.mark_charge
#check BGT.Gap.Power.Rotations.Sketch.next_payment
#print axioms BGT.Gap.Power.Rotations.Sketch.next_payment
#check BGT.Gap.Power.Rotations.Sketch.probe_energy_power
#print axioms BGT.Gap.Power.Rotations.Sketch.probe_energy_power
#check BGT.Gap.Power.Rotations.Sketch.probe_many_power
#print axioms BGT.Gap.Power.Rotations.Sketch.probe_many_power
#check BGT.Gap.Power.Rotations.Sketch.probe_cost_scale
#print axioms BGT.Gap.Power.Rotations.Sketch.probe_cost_scale
#check BGT.Gap.Power.Rotations.Sketch.probe_error_price
#print axioms BGT.Gap.Power.Rotations.Sketch.probe_error_price
#check BGT.Gap.Power.Rotations.Sketch.Detects.differences
#print axioms BGT.Gap.Power.Rotations.Sketch.Detects.differences
#check BGT.Gap.Power.Rotations.Sketch.Detects.translates
#print axioms BGT.Gap.Power.Rotations.Sketch.Detects.translates
#check BGT.Gap.Power.Rotations.Sketch.Tight.shift
#print axioms BGT.Gap.Power.Rotations.Sketch.Tight.shift
#check BGT.Gap.Power.Rotations.Sketch.ud.orbit
#print axioms BGT.Gap.Power.Rotations.Sketch.ud.orbit
#check BGT.Gap.Power.Rotations.Sketch.ud.probe
#print axioms BGT.Gap.Power.Rotations.Sketch.ud.probe
#check BGT.Gap.Power.Rotations.Sketch.ud.quad
#print axioms BGT.Gap.Power.Rotations.Sketch.ud.quad
#check BGT.Gap.Power.Rotations.Sketch.ud.unit_conj
#print axioms BGT.Gap.Power.Rotations.Sketch.ud.unit_conj
#check BGT.Gap.Power.Rotations.Sketch.ud.unit_mul
#print axioms BGT.Gap.Power.Rotations.Sketch.ud.unit_mul
#check BGT.Gap.Power.Rotations.Sketch.ud.unit_rel
#print axioms BGT.Gap.Power.Rotations.Sketch.ud.unit_rel
#check BGT.Gap.Power.Rotations.Sketch.shadow_done
#print axioms BGT.Gap.Power.Rotations.Sketch.shadow_done
#check BGT.Gap.Power.Rotations.Sketch.shadow_margin
#print axioms BGT.Gap.Power.Rotations.Sketch.shadow_margin
#check BGT.Gap.Power.Rotations.Sketch.shadow_start
#print axioms BGT.Gap.Power.Rotations.Sketch.shadow_start
#check BGT.Gap.Power.Rotations.Sketch.word_rate
#print axioms BGT.Gap.Power.Rotations.Sketch.word_rate
#check BGT.Gap.Power.Rotations.Sketch.local_reach
#print axioms BGT.Gap.Power.Rotations.Sketch.local_reach
#check BGT.Gap.Power.Rotations.Sketch.local_span
#print axioms BGT.Gap.Power.Rotations.Sketch.local_span
#check BGT.Gap.Power.Rotations.Sketch.CentralGap.refine
#print axioms BGT.Gap.Power.Rotations.Sketch.CentralGap.refine
#check BGT.Gap.Power.Rotations.Sketch.CentralGap.weaken
#print axioms BGT.Gap.Power.Rotations.Sketch.CentralGap.weaken
#check BGT.Gap.Power.Rotations.Sketch.final_cost
#print axioms BGT.Gap.Power.Rotations.Sketch.final_cost
#check BGT.Gap.Power.Rotations.Sketch.final_sum
#print axioms BGT.Gap.Power.Rotations.Sketch.final_sum
#check BGT.Gap.Power.Rotations.Sketch.ProbeCost.meta
#print axioms BGT.Gap.Power.Rotations.Sketch.ProbeCost.meta
#check BGT.Gap.Power.Rotations.Sketch.ProbeCost.shrink
#print axioms BGT.Gap.Power.Rotations.Sketch.ProbeCost.shrink
#check BGT.Gap.Power.Rotations.Sketch.Actions.transfer
#print axioms BGT.Gap.Power.Rotations.Sketch.Actions.transfer
#check BGT.Gap.Power.Rotations.Sketch.Active.blend
#print axioms BGT.Gap.Power.Rotations.Sketch.Active.blend
#check BGT.Gap.Power.Rotations.Sketch.Active.smooth
#print axioms BGT.Gap.Power.Rotations.Sketch.Active.smooth
#check BGT.Gap.Power.Rotations.Sketch.blend_bound
#print axioms BGT.Gap.Power.Rotations.Sketch.blend_bound
#check BGT.Gap.Power.Rotations.Sketch.blend_restrict
#print axioms BGT.Gap.Power.Rotations.Sketch.blend_restrict
#check BGT.Gap.Power.Rotations.Sketch.conjugate_blend
#print axioms BGT.Gap.Power.Rotations.Sketch.conjugate_blend
#check BGT.Gap.Power.Rotations.Sketch.PlaneBounds.above
#print axioms BGT.Gap.Power.Rotations.Sketch.PlaneBounds.above
#check BGT.Gap.Power.Rotations.Sketch.PlaneBounds.move
#print axioms BGT.Gap.Power.Rotations.Sketch.PlaneBounds.move
#check BGT.Gap.Power.Rotations.Sketch.ArcControl.plane
#print axioms BGT.Gap.Power.Rotations.Sketch.ArcControl.plane
#check BGT.Gap.Power.Rotations.Sketch.ArcControl.active
#print axioms BGT.Gap.Power.Rotations.Sketch.ArcControl.active
#check BGT.Gap.Power.Rotations.Sketch.active_projection
#print axioms BGT.Gap.Power.Rotations.Sketch.active_projection
#check BGT.Gap.Power.Rotations.Sketch.co_plane
#print axioms BGT.Gap.Power.Rotations.Sketch.co_plane
#check BGT.Gap.Power.Rotations.Sketch.PlaneBounds.aligned
#print axioms BGT.Gap.Power.Rotations.Sketch.PlaneBounds.aligned
#check BGT.Gap.Power.Rotations.Sketch.PlaneBounds.fine
#print axioms BGT.Gap.Power.Rotations.Sketch.PlaneBounds.fine
#check BGT.Gap.Power.Rotations.Sketch.addInverses_inside
#print axioms BGT.Gap.Power.Rotations.Sketch.addInverses_inside
#check BGT.Gap.Power.Rotations.Sketch.addInverses_lift
#print axioms BGT.Gap.Power.Rotations.Sketch.addInverses_lift
#check BGT.Gap.Power.Rotations.Sketch.addInverses_properties
#print axioms BGT.Gap.Power.Rotations.Sketch.addInverses_properties
#check BGT.Gap.Power.Rotations.Sketch.plane_polar
#print axioms BGT.Gap.Power.Rotations.Sketch.plane_polar
#check BGT.Gap.Power.Rotations.Sketch.shadows_relax
#print axioms BGT.Gap.Power.Rotations.Sketch.shadows_relax
#check BGT.Gap.Power.Rotations.Sketch.shadows_update
#print axioms BGT.Gap.Power.Rotations.Sketch.shadows_update
#check BGT.Gap.Power.Rotations.Sketch.PlaneBounds.restrictions
#print axioms BGT.Gap.Power.Rotations.Sketch.PlaneBounds.restrictions
#check BGT.Gap.Power.Rotations.Sketch.lifted_alphabet
#print axioms BGT.Gap.Power.Rotations.Sketch.lifted_alphabet
#check BGT.Gap.Power.Rotations.Sketch.PlaneBounds.injective
#print axioms BGT.Gap.Power.Rotations.Sketch.PlaneBounds.injective
#check BGT.Gap.Power.Rotations.Sketch.PlaneBounds.separate
#print axioms BGT.Gap.Power.Rotations.Sketch.PlaneBounds.separate
#check BGT.Gap.Power.Rotations.Sketch.NearOn.pull_phase
#print axioms BGT.Gap.Power.Rotations.Sketch.NearOn.pull_phase
#check BGT.Gap.Power.Rotations.Sketch.NearOn.switch
#print axioms BGT.Gap.Power.Rotations.Sketch.NearOn.switch
#check BGT.Gap.Power.Rotations.Sketch.shadows_high
#print axioms BGT.Gap.Power.Rotations.Sketch.shadows_high
#check BGT.Gap.Power.Rotations.Sketch.shadows_on
#print axioms BGT.Gap.Power.Rotations.Sketch.shadows_on
#check BGT.Gap.Power.Rotations.Sketch.shadows_unit
#print axioms BGT.Gap.Power.Rotations.Sketch.shadows_unit
#check BGT.Gap.Power.Rotations.Sketch.PlaneBounds.gap
#print axioms BGT.Gap.Power.Rotations.Sketch.PlaneBounds.gap
#check BGT.Gap.Power.Rotations.Sketch.shadows_word
#print axioms BGT.Gap.Power.Rotations.Sketch.shadows_word
#check BGT.Gap.Power.Rotations.Sketch.probe_action
#print axioms BGT.Gap.Power.Rotations.Sketch.probe_action
#check BGT.Gap.Power.Rotations.Sketch.probe_comm_eq
#print axioms BGT.Gap.Power.Rotations.Sketch.probe_comm_eq
#check BGT.Gap.Power.Rotations.Sketch.probe_blend
#print axioms BGT.Gap.Power.Rotations.Sketch.probe_blend
#check BGT.Gap.Power.Rotations.Sketch.probe_blend_bound
#print axioms BGT.Gap.Power.Rotations.Sketch.probe_blend_bound
#check BGT.Gap.Power.Rotations.Sketch.probe_conjugacy
#print axioms BGT.Gap.Power.Rotations.Sketch.probe_conjugacy
#check BGT.Gap.Power.Rotations.Sketch.probe_detect
#print axioms BGT.Gap.Power.Rotations.Sketch.probe_detect
#check BGT.Gap.Power.Rotations.Sketch.probe_fixed
#print axioms BGT.Gap.Power.Rotations.Sketch.probe_fixed
#check BGT.Gap.Power.Rotations.Sketch.probe_list
#print axioms BGT.Gap.Power.Rotations.Sketch.probe_list
#check BGT.Gap.Power.Rotations.Sketch.probe_inner_bound
#print axioms BGT.Gap.Power.Rotations.Sketch.probe_inner_bound
#check BGT.Gap.Power.Rotations.Sketch.probe_inner_close
#print axioms BGT.Gap.Power.Rotations.Sketch.probe_inner_close
#check BGT.Gap.Power.Rotations.Sketch.probe_save
#print axioms BGT.Gap.Power.Rotations.Sketch.probe_save
#check BGT.Gap.Power.Rotations.Sketch.probe_seed
#print axioms BGT.Gap.Power.Rotations.Sketch.probe_seed
#check BGT.Gap.Power.Rotations.Sketch.probe_word_move
#print axioms BGT.Gap.Power.Rotations.Sketch.probe_word_move
#check BGT.Gap.Power.Rotations.Sketch.probe_apply
#print axioms BGT.Gap.Power.Rotations.Sketch.probe_apply
#check BGT.Gap.Power.Rotations.Sketch.probe_energy
#print axioms BGT.Gap.Power.Rotations.Sketch.probe_energy
#check BGT.Gap.Power.Rotations.Sketch.probe_step
#print axioms BGT.Gap.Power.Rotations.Sketch.probe_step
#check BGT.Gap.Power.Rotations.Sketch.actions_inside
#print axioms BGT.Gap.Power.Rotations.Sketch.actions_inside
#check BGT.Gap.Power.Rotations.Sketch.actsInside.eq
#print axioms BGT.Gap.Power.Rotations.Sketch.actsInside.eq
#check BGT.Gap.Power.Rotations.Sketch.actsInside.witness
#print axioms BGT.Gap.Power.Rotations.Sketch.actsInside.witness
#check BGT.Gap.Power.Rotations.Sketch.acts_one
#print axioms BGT.Gap.Power.Rotations.Sketch.acts_one
#check BGT.Gap.Power.Rotations.Sketch.CommonPlane.adjust
#print axioms BGT.Gap.Power.Rotations.Sketch.CommonPlane.adjust
#check BGT.Gap.Power.Rotations.Sketch.CommonPlane.exchange
#print axioms BGT.Gap.Power.Rotations.Sketch.CommonPlane.exchange
#check BGT.Gap.Power.Rotations.Sketch.near_conjugates
#print axioms BGT.Gap.Power.Rotations.Sketch.near_conjugates
#check BGT.Gap.Power.Rotations.Sketch.axes_count
#print axioms BGT.Gap.Power.Rotations.Sketch.axes_count
#check BGT.Gap.Power.Rotations.Sketch.column_agreement
#print axioms BGT.Gap.Power.Rotations.Sketch.column_agreement
#check BGT.Gap.Power.Rotations.Sketch.PlaneBounds.alphabet
#print axioms BGT.Gap.Power.Rotations.Sketch.PlaneBounds.alphabet
#check BGT.Gap.Power.Rotations.Sketch.axesIn_correction
#print axioms BGT.Gap.Power.Rotations.Sketch.axesIn_correction
#check BGT.Gap.Power.Rotations.Sketch.axesIn_rank
#print axioms BGT.Gap.Power.Rotations.Sketch.axesIn_rank
#check BGT.Gap.Power.Rotations.Sketch.cosine_comm_error
#print axioms BGT.Gap.Power.Rotations.Sketch.cosine_comm_error
#check BGT.Gap.Power.Rotations.Sketch.ArcControl.cells
#print axioms BGT.Gap.Power.Rotations.Sketch.ArcControl.cells
#check BGT.Gap.Power.Rotations.Sketch.PlaneBounds.selection
#print axioms BGT.Gap.Power.Rotations.Sketch.PlaneBounds.selection
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.Scattered.chunks
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.Scattered.chunks
#check BGT.Gap.Power.Rotations.Sketch.action_column
#print axioms BGT.Gap.Power.Rotations.Sketch.action_column
#check BGT.Gap.Power.Rotations.Sketch.action_metric
#print axioms BGT.Gap.Power.Rotations.Sketch.action_metric
#check BGT.Gap.Power.Rotations.Sketch.acts_of_projection
#print axioms BGT.Gap.Power.Rotations.Sketch.acts_of_projection
#check BGT.Gap.Power.Rotations.Sketch.PlaneBounds.concentration
#print axioms BGT.Gap.Power.Rotations.Sketch.PlaneBounds.concentration
#check BGT.Gap.Power.Rotations.Sketch.PlaneBounds.no_cluster
#print axioms BGT.Gap.Power.Rotations.Sketch.PlaneBounds.no_cluster
#check BGT.Gap.Power.Rotations.Sketch.Summand.Parameters.control
#print axioms BGT.Gap.Power.Rotations.Sketch.Summand.Parameters.control
#check BGT.Gap.Power.Rotations.Sketch.Summand.Parameters.plane
#print axioms BGT.Gap.Power.Rotations.Sketch.Summand.Parameters.plane
#check BGT.Gap.Power.Rotations.Sketch.Summand.core_many
#print axioms BGT.Gap.Power.Rotations.Sketch.Summand.core_many
#check BGT.Gap.Power.Rotations.Sketch.Summand.core_room
#print axioms BGT.Gap.Power.Rotations.Sketch.Summand.core_room
#check BGT.Gap.Power.Rotations.Sketch.Summand.core_walk
#print axioms BGT.Gap.Power.Rotations.Sketch.Summand.core_walk
#check BGT.Gap.Power.Rotations.Sketch.axes_commute
#print axioms BGT.Gap.Power.Rotations.Sketch.axes_commute
#check BGT.Gap.Power.Rotations.Sketch.summand_correction
#print axioms BGT.Gap.Power.Rotations.Sketch.summand_correction
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.doubled_overlap
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.doubled_overlap
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.doubled_power
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.doubled_power
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.doubled_unit
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.doubled_unit
#check BGT.Gap.Power.Rotations.Sketch.Summand.Parameters.envelope
#print axioms BGT.Gap.Power.Rotations.Sketch.Summand.Parameters.envelope
#check BGT.Gap.Power.Rotations.Sketch.Summand.inclusion
#print axioms BGT.Gap.Power.Rotations.Sketch.Summand.inclusion
#check BGT.Gap.Power.Rotations.Sketch.Summand.six
#print axioms BGT.Gap.Power.Rotations.Sketch.Summand.six
#check BGT.Gap.Power.Rotations.Sketch.Summand.Parameters.basic
#print axioms BGT.Gap.Power.Rotations.Sketch.Summand.Parameters.basic
#check BGT.Gap.Power.Rotations.Sketch.Summand.Parameters.cut
#print axioms BGT.Gap.Power.Rotations.Sketch.Summand.Parameters.cut
#check BGT.Gap.Power.Rotations.Sketch.Summand.Parameters.fraction
#print axioms BGT.Gap.Power.Rotations.Sketch.Summand.Parameters.fraction
#check BGT.Gap.Power.Rotations.Sketch.Summand.Parameters.large
#print axioms BGT.Gap.Power.Rotations.Sketch.Summand.Parameters.large
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.gramComplex
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.gramComplex
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.gramSwap
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.gramSwap
#check BGT.Gap.Power.Rotations.Sketch.Summand.Parameters.count
#print axioms BGT.Gap.Power.Rotations.Sketch.Summand.Parameters.count
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.ball_inside
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.ball_inside
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.separated_sdiff
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.separated_sdiff
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.separated_union
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.separated_union
#check BGT.Gap.Power.Rotations.Sketch.Summand.depth
#print axioms BGT.Gap.Power.Rotations.Sketch.Summand.depth
#check BGT.Gap.Power.Rotations.Sketch.Summand.grow
#print axioms BGT.Gap.Power.Rotations.Sketch.Summand.grow
#check BGT.Gap.Power.Rotations.Sketch.Summand.horizon_le
#print axioms BGT.Gap.Power.Rotations.Sketch.Summand.horizon_le
#check BGT.Gap.Power.Rotations.Sketch.Summand.length
#print axioms BGT.Gap.Power.Rotations.Sketch.Summand.length
#check BGT.Gap.Power.Rotations.Sketch.score_columns
#print axioms BGT.Gap.Power.Rotations.Sketch.score_columns
#check BGT.Gap.Power.Rotations.Sketch.vec_rect_adjoint
#print axioms BGT.Gap.Power.Rotations.Sketch.vec_rect_adjoint
#check BGT.Gap.Power.Rotations.Sketch.vec_restriction
#print axioms BGT.Gap.Power.Rotations.Sketch.vec_restriction
#check BGT.Gap.Power.Rotations.Sketch.mean_column
#print axioms BGT.Gap.Power.Rotations.Sketch.mean_column
#check BGT.Gap.Power.Rotations.Sketch.Summand.no_start
#print axioms BGT.Gap.Power.Rotations.Sketch.Summand.no_start
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.overlap_large
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.overlap_large
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.overlap_rows
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.overlap_rows
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.overlap_total
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.overlap_total
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.Scattered.pack
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.Scattered.pack
#check BGT.Gap.Power.Rotations.Sketch.shadows_correlation
#print axioms BGT.Gap.Power.Rotations.Sketch.shadows_correlation
#check BGT.Gap.Power.Rotations.Sketch.shadows_pairs
#print axioms BGT.Gap.Power.Rotations.Sketch.shadows_pairs
#check BGT.Gap.Power.Rotations.Sketch.shadows_repeat
#print axioms BGT.Gap.Power.Rotations.Sketch.shadows_repeat
#check BGT.Gap.Power.Rotations.Sketch.Summand.cap
#print axioms BGT.Gap.Power.Rotations.Sketch.Summand.cap
#check BGT.Gap.Power.Rotations.Sketch.Summand.pay
#print axioms BGT.Gap.Power.Rotations.Sketch.Summand.pay
#check BGT.Gap.Power.Rotations.Sketch.Summand.step
#print axioms BGT.Gap.Power.Rotations.Sketch.Summand.step
#check BGT.Gap.Power.Rotations.Sketch.Summand.tower_nat
#print axioms BGT.Gap.Power.Rotations.Sketch.Summand.tower_nat
#check BGT.Gap.Power.Rotations.Sketch.Summand.unit
#print axioms BGT.Gap.Power.Rotations.Sketch.Summand.unit
#check BGT.Gap.Power.Rotations.Sketch.Summand.Parameters.budget
#print axioms BGT.Gap.Power.Rotations.Sketch.Summand.Parameters.budget
#check BGT.Gap.Power.Rotations.Sketch.Summand.gap_eq
#print axioms BGT.Gap.Power.Rotations.Sketch.Summand.gap_eq
#check BGT.Gap.Power.Rotations.Sketch.Summand.gap_slack
#print axioms BGT.Gap.Power.Rotations.Sketch.Summand.gap_slack
#check BGT.Gap.Power.Rotations.Sketch.Summand.pinch_price
#print axioms BGT.Gap.Power.Rotations.Sketch.Summand.pinch_price
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.phase_close
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.phase_close
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.phase_distance
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.phase_distance
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.root_delta
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.root_delta
#check BGT.Gap.Power.Rotations.Sketch.symm_bound
#print axioms BGT.Gap.Power.Rotations.Sketch.symm_bound
#check BGT.Gap.Power.Rotations.Sketch.symm_dist
#print axioms BGT.Gap.Power.Rotations.Sketch.symm_dist
#check BGT.Gap.Power.Rotations.Sketch.symm_error
#print axioms BGT.Gap.Power.Rotations.Sketch.symm_error
#check BGT.Gap.Power.Rotations.Sketch.symm_fixed
#print axioms BGT.Gap.Power.Rotations.Sketch.symm_fixed
#check BGT.Gap.Power.Rotations.Sketch.symmetrize_family
#print axioms BGT.Gap.Power.Rotations.Sketch.symmetrize_family
#check BGT.Gap.Power.Rotations.Sketch.self_gram_commutes
#print axioms BGT.Gap.Power.Rotations.Sketch.self_gram_commutes
#check BGT.Gap.Power.Rotations.Sketch.symmetric_polar
#print axioms BGT.Gap.Power.Rotations.Sketch.symmetric_polar
#check BGT.Gap.Power.Rotations.Sketch.Summand.Parameters.charge
#print axioms BGT.Gap.Power.Rotations.Sketch.Summand.Parameters.charge
#check BGT.Gap.Power.Rotations.Sketch.Summand.Parameters.labels
#print axioms BGT.Gap.Power.Rotations.Sketch.Summand.Parameters.labels
#check BGT.Gap.Power.Rotations.Sketch.Summand.Parameters.population
#print axioms BGT.Gap.Power.Rotations.Sketch.Summand.Parameters.population
#check BGT.Gap.Power.Rotations.Sketch.Summand.Parameters.test
#print axioms BGT.Gap.Power.Rotations.Sketch.Summand.Parameters.test
#check BGT.Gap.Power.Rotations.Sketch.refl_commutes
#print axioms BGT.Gap.Power.Rotations.Sketch.refl_commutes
#check BGT.Gap.Power.Rotations.Sketch.refl_def
#print axioms BGT.Gap.Power.Rotations.Sketch.refl_def
#check BGT.Gap.Power.Rotations.Sketch.refl_disp
#print axioms BGT.Gap.Power.Rotations.Sketch.refl_disp
#check BGT.Gap.Power.Rotations.Sketch.refl_estimate
#print axioms BGT.Gap.Power.Rotations.Sketch.refl_estimate
#check BGT.Gap.Power.Rotations.Sketch.refl_fixed
#print axioms BGT.Gap.Power.Rotations.Sketch.refl_fixed
#check BGT.Gap.Power.Rotations.Sketch.refl_involution
#print axioms BGT.Gap.Power.Rotations.Sketch.refl_involution
#check BGT.Gap.Power.Rotations.Sketch.PlaneBounds.return_cluster
#print axioms BGT.Gap.Power.Rotations.Sketch.PlaneBounds.return_cluster
#check BGT.Gap.Power.Rotations.Sketch.Summand.Parameters.cost
#print axioms BGT.Gap.Power.Rotations.Sketch.Summand.Parameters.cost
#check BGT.Gap.Power.Rotations.Sketch.Summand.Parameters.fit
#print axioms BGT.Gap.Power.Rotations.Sketch.Summand.Parameters.fit
#check BGT.Gap.Power.Rotations.Sketch.Summand.Parameters.range
#print axioms BGT.Gap.Power.Rotations.Sketch.Summand.Parameters.range
#check BGT.Gap.Power.Rotations.Sketch.Summand.Parameters.trace
#print axioms BGT.Gap.Power.Rotations.Sketch.Summand.Parameters.trace
#check BGT.Gap.Power.Rotations.Sketch.Summand.Parameters.trim
#print axioms BGT.Gap.Power.Rotations.Sketch.Summand.Parameters.trim
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.overlap_many
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.overlap_many
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.shadows_scattered
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.shadows_scattered
#check BGT.Gap.Power.Rotations.Sketch.PlaneBounds.total
#print axioms BGT.Gap.Power.Rotations.Sketch.PlaneBounds.total
#check BGT.Gap.Power.Rotations.Sketch.shadows_compress
#print axioms BGT.Gap.Power.Rotations.Sketch.shadows_compress
#check BGT.Gap.Power.Rotations.Sketch.shadows_trace
#print axioms BGT.Gap.Power.Rotations.Sketch.shadows_trace
#check BGT.Gap.Power.Rotations.Sketch.trace_complement
#print axioms BGT.Gap.Power.Rotations.Sketch.trace_complement
#check BGT.Gap.Power.Rotations.Sketch.trace_compression
#print axioms BGT.Gap.Power.Rotations.Sketch.trace_compression
#check BGT.Gap.Power.Rotations.Sketch.Ready.high_gap
#print axioms BGT.Gap.Power.Rotations.Sketch.Ready.high_gap
#check BGT.Gap.Power.Rotations.Sketch.Summand.access
#print axioms BGT.Gap.Power.Rotations.Sketch.Summand.access
#check BGT.Gap.Power.Rotations.Sketch.Summand.bracket
#print axioms BGT.Gap.Power.Rotations.Sketch.Summand.bracket
#check BGT.Gap.Power.Rotations.Sketch.Summand.conjugates
#print axioms BGT.Gap.Power.Rotations.Sketch.Summand.conjugates
#check BGT.Gap.Power.Rotations.Sketch.Summand.diff
#print axioms BGT.Gap.Power.Rotations.Sketch.Summand.diff
#check BGT.Gap.Power.Rotations.Sketch.Summand.orbit
#print axioms BGT.Gap.Power.Rotations.Sketch.Summand.orbit
#check BGT.Gap.Power.Rotations.dense_linear
#print axioms BGT.Gap.Power.Rotations.dense_linear
#check BGT.Gap.Power.Test.comm_control
#print axioms BGT.Gap.Power.Test.comm_control
#check BGT.Gap.Power.Test.comm_cost
#print axioms BGT.Gap.Power.Test.comm_cost
#check BGT.Gap.Power.Test.tail_cost
#print axioms BGT.Gap.Power.Test.tail_cost
#check BGT.Gap.Power.Wave.cost_wave
#print axioms BGT.Gap.Power.Wave.cost_wave
#check BGT.Gap.Power.Wave.room_wave
#print axioms BGT.Gap.Power.Wave.room_wave
#check BGT.Gap.Power.Wave.start_wave
#print axioms BGT.Gap.Power.Wave.start_wave
#check BGT.Gap.Power.Test.charge
#print axioms BGT.Gap.Power.Test.charge
#check BGT.Gap.Power.Test.charge_exp
#print axioms BGT.Gap.Power.Test.charge_exp
#check BGT.Gap.Power.Test.charge_low
#print axioms BGT.Gap.Power.Test.charge_low
#check BGT.Gap.Power.Test.signal_cost
#print axioms BGT.Gap.Power.Test.signal_cost
#check BGT.Gap.Power.Test.size_fit
#print axioms BGT.Gap.Power.Test.size_fit
#check BGT.Gap.Power.Compression.jump_word
#print axioms BGT.Gap.Power.Compression.jump_word
#check BGT.Gap.Power.Compression.return_cost
#print axioms BGT.Gap.Power.Compression.return_cost
#check BGT.Gap.Power.Wave.Source.inside
#print axioms BGT.Gap.Power.Wave.Source.inside
#check BGT.Gap.Power.Wave.Source.norm_lower
#print axioms BGT.Gap.Power.Wave.Source.norm_lower
#check BGT.Gap.Power.Wave.Source.return_ball
#print axioms BGT.Gap.Power.Wave.Source.return_ball
#check BGT.Gap.Power.TowerRoom.angle_cost
#print axioms BGT.Gap.Power.TowerRoom.angle_cost
#check BGT.Gap.Power.TowerRoom.big_cast
#print axioms BGT.Gap.Power.TowerRoom.big_cast
#check BGT.Gap.Power.TowerRoom.last_cost
#print axioms BGT.Gap.Power.TowerRoom.last_cost
#check BGT.Gap.Power.TowerRoom.last_small
#print axioms BGT.Gap.Power.TowerRoom.last_small
#check BGT.Gap.Power.TowerRoom.room
#print axioms BGT.Gap.Power.TowerRoom.room
#check BGT.Gap.Power.TowerRoom.seed_len
#print axioms BGT.Gap.Power.TowerRoom.seed_len
#check BGT.Gap.Power.TowerRoom.spin_len
#print axioms BGT.Gap.Power.TowerRoom.spin_len
#check BGT.Gap.Power.TowerRoom.tier_len
#print axioms BGT.Gap.Power.TowerRoom.tier_len
#check BGT.Gap.Power.TowerRoom.all_small
#print axioms BGT.Gap.Power.TowerRoom.all_small
#check BGT.Gap.Power.TowerRoom.decay
#print axioms BGT.Gap.Power.TowerRoom.decay
#check BGT.Gap.Power.TowerRoom.start_angle
#print axioms BGT.Gap.Power.TowerRoom.start_angle
#check BGT.Gap.Power.Least.base
#print axioms BGT.Gap.Power.Least.base
#check BGT.Gap.Power.Least.miss
#print axioms BGT.Gap.Power.Least.miss
#check BGT.Gap.Power.Least.out
#print axioms BGT.Gap.Power.Least.out
#check BGT.Gap.Power.Least.prior_series
#print axioms BGT.Gap.Power.Least.prior_series
#check BGT.Gap.Power.Least.thin
#print axioms BGT.Gap.Power.Least.thin
#check BGT.Gap.Power.Least.wp
#print axioms BGT.Gap.Power.Least.wp
#check BGT.Gap.Power.least
#print axioms BGT.Gap.Power.least
#check BGT.Gap.Power.Least.ker_chain
#print axioms BGT.Gap.Power.Least.ker_chain
#check BGT.Gap.Power.Least.no_normal
#print axioms BGT.Gap.Power.Least.no_normal
#check BGT.Gap.Power.Least.quotient_chain
#print axioms BGT.Gap.Power.Least.quotient_chain
#check BGT.Gap.Power.Least.spin_bound
#print axioms BGT.Gap.Power.Least.spin_bound
#check BGT.Gap.Power.Scale.big
#print axioms BGT.Gap.Power.Scale.big
#check BGT.Gap.Power.Scale.bit_size
#print axioms BGT.Gap.Power.Scale.bit_size
#check BGT.Gap.Power.Scale.enough
#print axioms BGT.Gap.Power.Scale.enough
#check BGT.Gap.Power.Scale.fail
#print axioms BGT.Gap.Power.Scale.fail
#check BGT.Gap.Power.Scale.full
#print axioms BGT.Gap.Power.Scale.full
#check BGT.Gap.Power.TowerRoom.lower
#print axioms BGT.Gap.Power.TowerRoom.lower
#check BGT.Gap.Power.Scale.from_operators
#print axioms BGT.Gap.Power.Scale.from_operators
#check BGT.Gap.Power.Separated.apart
#print axioms BGT.Gap.Power.Separated.apart
#check BGT.Gap.Power.compress_precision
#print axioms BGT.Gap.Power.compress_precision
#check BGT.Gap.Power.build_room
#print axioms BGT.Gap.Power.build_room
#check BGT.Gap.Power.horizon
#print axioms BGT.Gap.Power.horizon
#check BGT.Gap.Power.power_room
#print axioms BGT.Gap.Power.power_room
#check BGT.Gap.Power.level_high
#print axioms BGT.Gap.Power.level_high
#check BGT.Gap.Power.level_step
#print axioms BGT.Gap.Power.level_step
#check BGT.Gap.Power.scale_power
#print axioms BGT.Gap.Power.scale_power
#check BGT.Gap.Power.unit_criterion
#print axioms BGT.Gap.Power.unit_criterion
#check BGT.Gap.Power.MatrixBound.common
#print axioms BGT.Gap.Power.MatrixBound.common
#check BGT.Gap.Power.Sequence.common
#print axioms BGT.Gap.Power.Sequence.common
#check BGT.Gap.Power.power_exchange
#print axioms BGT.Gap.Power.power_exchange
#check BGT.Gap.Power.rotation_precision
#print axioms BGT.Gap.Power.rotation_precision
#check BGT.Gap.Power.Rotations.BlockExpansion.saving
#print axioms BGT.Gap.Power.Rotations.BlockExpansion.saving
#check BGT.Gap.Power.Rotations.Schedule.nonneg
#print axioms BGT.Gap.Power.Rotations.Schedule.nonneg
#check BGT.Gap.Power.Rotations.gain_of_expansion
#print axioms BGT.Gap.Power.Rotations.gain_of_expansion
#check BGT.Gap.Power.Rotations.Sketch.diffs_eval
#print axioms BGT.Gap.Power.Rotations.Sketch.diffs_eval
#check BGT.Gap.Power.Rotations.Sketch.mean_difference
#print axioms BGT.Gap.Power.Rotations.Sketch.mean_difference
#check BGT.Gap.Power.Rotations.Sketch.relatives_inv
#print axioms BGT.Gap.Power.Rotations.Sketch.relatives_inv
#check BGT.Gap.Power.Rotations.Sketch.sym_eval
#print axioms BGT.Gap.Power.Rotations.Sketch.sym_eval
#check BGT.Gap.Power.Rotations.Sketch.sym_short
#print axioms BGT.Gap.Power.Rotations.Sketch.sym_short
#check BGT.Gap.Power.Rotations.Sketch.fullDiff_eq
#print axioms BGT.Gap.Power.Rotations.Sketch.fullDiff_eq
#check BGT.Gap.Power.Rotations.Sketch.interchange_finset
#print axioms BGT.Gap.Power.Rotations.Sketch.interchange_finset
#check BGT.Gap.Power.Rotations.Sketch.iterate_motion
#print axioms BGT.Gap.Power.Rotations.Sketch.iterate_motion
#check BGT.Gap.Power.Rotations.Sketch.motion_mean
#print axioms BGT.Gap.Power.Rotations.Sketch.motion_mean
#check BGT.Gap.Power.Rotations.Sketch.detected_size
#print axioms BGT.Gap.Power.Rotations.Sketch.detected_size
#check BGT.Gap.Power.Rotations.Sketch.op_le_separation
#print axioms BGT.Gap.Power.Rotations.Sketch.op_le_separation
#check BGT.Gap.Power.Rotations.Sketch.point_unit
#print axioms BGT.Gap.Power.Rotations.Sketch.point_unit
#check BGT.Gap.Power.Rotations.Sketch.separation_eq
#print axioms BGT.Gap.Power.Rotations.Sketch.separation_eq
#check BGT.Gap.Power.Rotations.Sketch.separation_le
#print axioms BGT.Gap.Power.Rotations.Sketch.separation_le
#check BGT.Gap.Power.Rotations.Sketch.separation_left
#print axioms BGT.Gap.Power.Rotations.Sketch.separation_left
#check BGT.Gap.Power.Rotations.Sketch.separation_right
#print axioms BGT.Gap.Power.Rotations.Sketch.separation_right
#check BGT.Gap.Power.Rotations.Sketch.separation_symm
#print axioms BGT.Gap.Power.Rotations.Sketch.separation_symm
#check BGT.Gap.Power.Rotations.Sketch.separation_tri
#print axioms BGT.Gap.Power.Rotations.Sketch.separation_tri
#check BGT.Gap.Power.Rotations.Sketch.separation_turn
#print axioms BGT.Gap.Power.Rotations.Sketch.separation_turn
#check BGT.Gap.Power.Rotations.Sketch.trace_turn
#print axioms BGT.Gap.Power.Rotations.Sketch.trace_turn
#check BGT.Gap.Power.Rotations.Sketch.turn_inv
#print axioms BGT.Gap.Power.Rotations.Sketch.turn_inv
#check BGT.Gap.Power.Rotations.Sketch.turn_mul
#print axioms BGT.Gap.Power.Rotations.Sketch.turn_mul
#check BGT.Gap.Power.Rotations.Sketch.Apart.card_image
#print axioms BGT.Gap.Power.Rotations.Sketch.Apart.card_image
#check BGT.Gap.Power.Rotations.Sketch.Apart.image
#print axioms BGT.Gap.Power.Rotations.Sketch.Apart.image
#check BGT.Gap.Power.Rotations.Sketch.Apart.mono
#print axioms BGT.Gap.Power.Rotations.Sketch.Apart.mono
#check BGT.Gap.Power.Rotations.Sketch.Apart.restrict
#print axioms BGT.Gap.Power.Rotations.Sketch.Apart.restrict
#check BGT.Gap.Power.Rotations.Sketch.Apart.right
#print axioms BGT.Gap.Power.Rotations.Sketch.Apart.right
#check BGT.Gap.Power.Rotations.Sketch.Net.assign
#print axioms BGT.Gap.Power.Rotations.Sketch.Net.assign
#check BGT.Gap.Power.Rotations.Sketch.Net.nonempty
#print axioms BGT.Gap.Power.Rotations.Sketch.Net.nonempty
#check BGT.Gap.Power.Rotations.Sketch.rot_net
#print axioms BGT.Gap.Power.Rotations.Sketch.rot_net
#check BGT.Gap.Power.Rotations.Sketch.peak_high
#print axioms BGT.Gap.Power.Rotations.Sketch.peak_high
#check BGT.Gap.Power.Rotations.Sketch.peak_integrable
#print axioms BGT.Gap.Power.Rotations.Sketch.peak_integrable
#check BGT.Gap.Power.Rotations.Sketch.peak_mean
#print axioms BGT.Gap.Power.Rotations.Sketch.peak_mean
#check BGT.Gap.Power.Rotations.Sketch.peak_pos
#print axioms BGT.Gap.Power.Rotations.Sketch.peak_pos
#check BGT.Gap.Power.Rotations.Sketch.radial_cont
#print axioms BGT.Gap.Power.Rotations.Sketch.radial_cont
#check BGT.Gap.Power.Rotations.Sketch.radial_norm
#print axioms BGT.Gap.Power.Rotations.Sketch.radial_norm
#check BGT.Gap.Power.Rotations.Sketch.radial_pos
#print axioms BGT.Gap.Power.Rotations.Sketch.radial_pos
#check BGT.Gap.Power.Rotations.Sketch.radial_rot
#print axioms BGT.Gap.Power.Rotations.Sketch.radial_rot
#check BGT.Gap.Power.Rotations.Sketch.radial_scale
#print axioms BGT.Gap.Power.Rotations.Sketch.radial_scale
#check BGT.Gap.Power.Rotations.Sketch.radial_small
#print axioms BGT.Gap.Power.Rotations.Sketch.radial_small
#check BGT.Gap.Power.Rotations.Sketch.away_axis
#print axioms BGT.Gap.Power.Rotations.Sketch.away_axis
#check BGT.Gap.Power.Rotations.Sketch.away_bound
#print axioms BGT.Gap.Power.Rotations.Sketch.away_bound
#check BGT.Gap.Power.Rotations.Sketch.away_lipschitz
#print axioms BGT.Gap.Power.Rotations.Sketch.away_lipschitz
#check BGT.Gap.Power.Rotations.Sketch.away_move
#print axioms BGT.Gap.Power.Rotations.Sketch.away_move
#check BGT.Gap.Power.Rotations.Sketch.away_rot
#print axioms BGT.Gap.Power.Rotations.Sketch.away_rot
#check BGT.Gap.Power.Fractional.exchange
#print axioms BGT.Gap.Power.Fractional.exchange
#check BGT.Gap.Power.Fractional.scale
#print axioms BGT.Gap.Power.Fractional.scale
#check BGT.Gap.Power.Rotations.Sketch.JetTable.apart
#print axioms BGT.Gap.Power.Rotations.Sketch.JetTable.apart
#check BGT.Gap.Power.Rotations.Sketch.gain_block
#print axioms BGT.Gap.Power.Rotations.Sketch.gain_block
#check BGT.Gap.Power.Ratio.price_pos
#print axioms BGT.Gap.Power.Ratio.price_pos
#check BGT.Gap.Power.Ratio.select_scale
#print axioms BGT.Gap.Power.Ratio.select_scale
#check BGT.Gap.Power.Ratio.stop
#print axioms BGT.Gap.Power.Ratio.stop
#check BGT.Gap.Power.Ratio.target_fit
#print axioms BGT.Gap.Power.Ratio.target_fit
#check BGT.Gap.Power.Ratio.First.no_through
#print axioms BGT.Gap.Power.Ratio.First.no_through
#check BGT.Gap.Power.Ratio.First.realized
#print axioms BGT.Gap.Power.Ratio.First.realized
#check BGT.Gap.Power.Ratio.weight_count
#print axioms BGT.Gap.Power.Ratio.weight_count
#check BGT.Gap.Power.Ratio.average_cut
#print axioms BGT.Gap.Power.Ratio.average_cut
#check BGT.Gap.Power.Ratio.ratio_comm
#print axioms BGT.Gap.Power.Ratio.ratio_comm
#check BGT.Gap.Power.Ratio.relative_cut
#print axioms BGT.Gap.Power.Ratio.relative_cut
#check BGT.Gap.Power.Ratio.residual_cost
#print axioms BGT.Gap.Power.Ratio.residual_cost
#check BGT.Gap.Power.Ratio.Frame.alpha
#print axioms BGT.Gap.Power.Ratio.Frame.alpha
#check BGT.Gap.Power.Ratio.Frame.from_tests
#print axioms BGT.Gap.Power.Ratio.Frame.from_tests
#check BGT.Gap.Power.Ratio.Frame.all_small
#print axioms BGT.Gap.Power.Ratio.Frame.all_small
#check BGT.Gap.Power.Ratio.Frame.decay
#print axioms BGT.Gap.Power.Ratio.Frame.decay
#check BGT.Gap.Power.Ratio.Frame.last_small
#print axioms BGT.Gap.Power.Ratio.Frame.last_small
#check BGT.Gap.Power.Ratio.Frame.start_angle
#print axioms BGT.Gap.Power.Ratio.Frame.start_angle
#check BGT.Gap.Power.Ratio.Frame.apart
#print axioms BGT.Gap.Power.Ratio.Frame.apart
#check BGT.Gap.Power.Ratio.Frame.realize
#print axioms BGT.Gap.Power.Ratio.Frame.realize
#check BGT.Gap.Power.Ratio.Frame.angle_close
#print axioms BGT.Gap.Power.Ratio.Frame.angle_close
#check BGT.Gap.Power.Ratio.Frame.coord_bound
#print axioms BGT.Gap.Power.Ratio.Frame.coord_bound
#check BGT.Gap.Power.Ratio.Frame.coord_close
#print axioms BGT.Gap.Power.Ratio.Frame.coord_close
#check BGT.Gap.Power.Ratio.Frame.coord_eq
#print axioms BGT.Gap.Power.Ratio.Frame.coord_eq
#check BGT.Gap.Power.Ratio.Frame.dim
#print axioms BGT.Gap.Power.Ratio.Frame.dim
#check BGT.Gap.Power.Ratio.Frame.diff_est
#print axioms BGT.Gap.Power.Ratio.Frame.diff_est
#check BGT.Gap.Power.Ratio.Frame.fine
#print axioms BGT.Gap.Power.Ratio.Frame.fine
#check BGT.Gap.Power.Ratio.Frame.wide
#print axioms BGT.Gap.Power.Ratio.Frame.wide
#check BGT.Gap.Power.Ratio.Frame.conjugate_cost
#print axioms BGT.Gap.Power.Ratio.Frame.conjugate_cost
#check BGT.Gap.Power.Ratio.Frame.fine_conjugate
#print axioms BGT.Gap.Power.Ratio.Frame.fine_conjugate
#check BGT.Gap.Power.Ratio.Frame.kernel
#print axioms BGT.Gap.Power.Ratio.Frame.kernel
#check BGT.Gap.Power.Ratio.Frame.through
#print axioms BGT.Gap.Power.Ratio.Frame.through
#check BGT.Gap.Power.Ratio.Frame.alternative
#print axioms BGT.Gap.Power.Ratio.Frame.alternative
#check BGT.Gap.Power.Ratio.parameters
#print axioms BGT.Gap.Power.Ratio.parameters
#check BGT.Gap.Power.Ratio.polynomial
#print axioms BGT.Gap.Power.Ratio.polynomial
#check BGT.Gap.Power.Ratio.two_high
#print axioms BGT.Gap.Power.Ratio.two_high
#check BGT.Gap.Power.Ratio.two_pos
#print axioms BGT.Gap.Power.Ratio.two_pos
#check BGT.Gap.Power.Ratio.Parameters.big
#print axioms BGT.Gap.Power.Ratio.Parameters.big
#check BGT.Gap.Power.Ratio.Parameters.cap
#print axioms BGT.Gap.Power.Ratio.Parameters.cap
#check BGT.Gap.Power.Ratio.Parameters.cast
#print axioms BGT.Gap.Power.Ratio.Parameters.cast
#check BGT.Gap.Power.Ratio.Parameters.dense
#print axioms BGT.Gap.Power.Ratio.Parameters.dense
#check BGT.Gap.Power.Ratio.Parameters.dimension
#print axioms BGT.Gap.Power.Ratio.Parameters.dimension
#check BGT.Gap.Power.Ratio.Parameters.dk
#print axioms BGT.Gap.Power.Ratio.Parameters.dk
#check BGT.Gap.Power.Ratio.Parameters.dsmall
#print axioms BGT.Gap.Power.Ratio.Parameters.dsmall
#check BGT.Gap.Power.Ratio.Parameters.enough
#print axioms BGT.Gap.Power.Ratio.Parameters.enough
#check BGT.Gap.Power.Ratio.Parameters.high_e
#print axioms BGT.Gap.Power.Ratio.Parameters.high_e
#check BGT.Gap.Power.Ratio.Parameters.hp
#print axioms BGT.Gap.Power.Ratio.Parameters.hp
#check BGT.Gap.Power.Ratio.Parameters.hsmall
#print axioms BGT.Gap.Power.Ratio.Parameters.hsmall
#check BGT.Gap.Power.Ratio.Parameters.jp
#print axioms BGT.Gap.Power.Ratio.Parameters.jp
#check BGT.Gap.Power.Ratio.Parameters.logeq
#print axioms BGT.Gap.Power.Ratio.Parameters.logeq
#check BGT.Gap.Power.Ratio.Parameters.logle
#print axioms BGT.Gap.Power.Ratio.Parameters.logle
#check BGT.Gap.Power.Ratio.Parameters.logp
#print axioms BGT.Gap.Power.Ratio.Parameters.logp
#check BGT.Gap.Power.Ratio.Parameters.lp
#print axioms BGT.Gap.Power.Ratio.Parameters.lp
#check BGT.Gap.Power.Ratio.Parameters.me
#print axioms BGT.Gap.Power.Ratio.Parameters.me
#check BGT.Gap.Power.Ratio.Parameters.poly
#print axioms BGT.Gap.Power.Ratio.Parameters.poly
#check BGT.Gap.Power.Ratio.Parameters.words
#print axioms BGT.Gap.Power.Ratio.Parameters.words
#check BGT.Gap.Power.Ratio.Parameters.epos
#print axioms BGT.Gap.Power.Ratio.Parameters.epos
#check BGT.Gap.Power.Ratio.Parameters.fine_size
#print axioms BGT.Gap.Power.Ratio.Parameters.fine_size
#check BGT.Gap.Power.Ratio.Parameters.hj
#print axioms BGT.Gap.Power.Ratio.Parameters.hj
#check BGT.Gap.Power.Ratio.Parameters.hle
#print axioms BGT.Gap.Power.Ratio.Parameters.hle
#check BGT.Gap.Power.Ratio.Parameters.init_size
#print axioms BGT.Gap.Power.Ratio.Parameters.init_size
#check BGT.Gap.Power.Ratio.Parameters.inner
#print axioms BGT.Gap.Power.Ratio.Parameters.inner
#check BGT.Gap.Power.Ratio.Parameters.jb
#print axioms BGT.Gap.Power.Ratio.Parameters.jb
#check BGT.Gap.Power.Ratio.Parameters.jl
#print axioms BGT.Gap.Power.Ratio.Parameters.jl
#check BGT.Gap.Power.Ratio.Parameters.linear_cost
#print axioms BGT.Gap.Power.Ratio.Parameters.linear_cost
#check BGT.Gap.Power.Ratio.Parameters.num
#print axioms BGT.Gap.Power.Ratio.Parameters.num
#check BGT.Gap.Power.Ratio.Parameters.thick
#print axioms BGT.Gap.Power.Ratio.Parameters.thick
#check BGT.Gap.Power.Ratio.Parameters.one
#print axioms BGT.Gap.Power.Ratio.Parameters.one
#check BGT.Gap.Power.Ratio.Parameters.posL
#print axioms BGT.Gap.Power.Ratio.Parameters.posL
#check BGT.Gap.Power.Ratio.Parameters.test_high
#print axioms BGT.Gap.Power.Ratio.Parameters.test_high
#check BGT.Gap.Power.Ratio.Parameters.test_low
#print axioms BGT.Gap.Power.Ratio.Parameters.test_low
#check BGT.Gap.Power.Ratio.Parameters.trace_price
#print axioms BGT.Gap.Power.Ratio.Parameters.trace_price
#check BGT.Gap.Power.Ratio.Parameters.comparison
#print axioms BGT.Gap.Power.Ratio.Parameters.comparison
#check BGT.Gap.Power.Ratio.Parameters.radius
#print axioms BGT.Gap.Power.Ratio.Parameters.radius
#check BGT.Gap.Power.Ratio.Parameters.room
#print axioms BGT.Gap.Power.Ratio.Parameters.room
#check BGT.Gap.Power.Ratio.Parameters.spin_room
#print axioms BGT.Gap.Power.Ratio.Parameters.spin_room
#check BGT.Gap.Power.Ratio.Parameters.volume
#print axioms BGT.Gap.Power.Ratio.Parameters.volume
#check BGT.Gap.Power.Ratio.Parameters.within
#print axioms BGT.Gap.Power.Ratio.Parameters.within
#check BGT.Gap.Power.Ratio.Parameters.scale
#print axioms BGT.Gap.Power.Ratio.Parameters.scale
#check BGT.Gap.Power.Ratio.Parameters.times
#print axioms BGT.Gap.Power.Ratio.Parameters.times
#check BGT.Gap.Power.Ratio.Parameters.tower
#print axioms BGT.Gap.Power.Ratio.Parameters.tower
#check BGT.Gap.Power.Ratio.Parameters.fine
#print axioms BGT.Gap.Power.Ratio.Parameters.fine
#check BGT.Gap.Power.Ratio.Parameters.long
#print axioms BGT.Gap.Power.Ratio.Parameters.long
#check BGT.Gap.Power.Ratio.Parameters.net
#print axioms BGT.Gap.Power.Ratio.Parameters.net
#check BGT.Gap.Power.Ratio.Parameters.return_cost
#print axioms BGT.Gap.Power.Ratio.Parameters.return_cost
#check BGT.Gap.Power.Ratio.Parameters.tiny
#print axioms BGT.Gap.Power.Ratio.Parameters.tiny
#check BGT.Gap.Power.Ratio.Parameters.tiny_last
#print axioms BGT.Gap.Power.Ratio.Parameters.tiny_last
#check BGT.Gap.Power.Ratio.pay_return
#print axioms BGT.Gap.Power.Ratio.pay_return
#check BGT.Gap.Power.Ratio.Parameters.trace_room
#print axioms BGT.Gap.Power.Ratio.Parameters.trace_room
#check BGT.Gap.Power.Ratio.Parameters.wave_cost
#print axioms BGT.Gap.Power.Ratio.Parameters.wave_cost
#check BGT.Gap.Power.Ratio.Parameters.wave_large
#print axioms BGT.Gap.Power.Ratio.Parameters.wave_large
#check BGT.Gap.Power.Ratio.Parameters.wave_start
#print axioms BGT.Gap.Power.Ratio.Parameters.wave_start
#check BGT.Gap.Power.Ratio.Parameters.wave_time
#print axioms BGT.Gap.Power.Ratio.Parameters.wave_time
#check BGT.Gap.Power.Ratio.Parameters.drift
#print axioms BGT.Gap.Power.Ratio.Parameters.drift
#check BGT.Gap.Power.Ratio.Parameters.fit
#print axioms BGT.Gap.Power.Ratio.Parameters.fit
#check BGT.Gap.Power.Ratio.Parameters.score_size
#print axioms BGT.Gap.Power.Ratio.Parameters.score_size
#check BGT.Gap.Power.Ratio.Parameters.score_time
#print axioms BGT.Gap.Power.Ratio.Parameters.score_time
#check BGT.Gap.Power.Ratio.Parameters.cap_bit
#print axioms BGT.Gap.Power.Ratio.Parameters.cap_bit
#check BGT.Gap.Power.Ratio.Parameters.cap_test
#print axioms BGT.Gap.Power.Ratio.Parameters.cap_test
#check BGT.Gap.Power.Ratio.Parameters.cap_wave
#print axioms BGT.Gap.Power.Ratio.Parameters.cap_wave
#check BGT.Gap.Power.Ratio.Parameters.out
#print axioms BGT.Gap.Power.Ratio.Parameters.out
#check BGT.Gap.Power.Ratio.Parameters.overlap
#print axioms BGT.Gap.Power.Ratio.Parameters.overlap
#check BGT.Gap.Power.Ratio.Parameters.base_room
#print axioms BGT.Gap.Power.Ratio.Parameters.base_room
#check BGT.Gap.Power.Ratio.Parameters.estimate
#print axioms BGT.Gap.Power.Ratio.Parameters.estimate
#check BGT.Gap.Power.Ratio.Parameters.dichotomy
#print axioms BGT.Gap.Power.Ratio.Parameters.dichotomy
#check BGT.Gap.Power.Ratio.Parameters.wide_cost
#print axioms BGT.Gap.Power.Ratio.Parameters.wide_cost
#check BGT.Gap.Power.Ratio.Parameters.fit_orders
#print axioms BGT.Gap.Power.Ratio.Parameters.fit_orders
#check BGT.Gap.Power.Ratio.diameter_room
#print axioms BGT.Gap.Power.Ratio.diameter_room
#check BGT.Gap.Power.Ratio.ten_bound
#print axioms BGT.Gap.Power.Ratio.ten_bound
#check BGT.Gap.Power.Rotations.Sketch.Summand.Parameters.plane_of_control
#print axioms BGT.Gap.Power.Rotations.Sketch.Summand.Parameters.plane_of_control
#check BGT.Gap.Power.Rotations.Sketch.Summand.symmetric_powers
#print axioms BGT.Gap.Power.Rotations.Sketch.Summand.symmetric_powers
#check BGT.Gap.Power.Rotations.Sketch.Summand.Parameters.count_on
#print axioms BGT.Gap.Power.Rotations.Sketch.Summand.Parameters.count_on
#check BGT.Gap.Power.Rotations.Sketch.Summand.commute_powers
#print axioms BGT.Gap.Power.Rotations.Sketch.Summand.commute_powers
#check BGT.Gap.Power.Rotations.Sketch.Summand.scaled_polynomial_le_tower
#print axioms BGT.Gap.Power.Rotations.Sketch.Summand.scaled_polynomial_le_tower
#check BGT.Gap.Power.Rotations.Sketch.Sampling.spread_amplify
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.spread_amplify
#check BGT.Gap.Power.Rotations.Sketch.Sampling.spread_base
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.spread_base
#check BGT.Gap.Power.Rotations.Sketch.Sampling.spread_ceiling
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.spread_ceiling
#check BGT.Gap.Power.Rotations.Sketch.Sampling.spread_box
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.spread_box
#check BGT.Gap.Power.Rotations.Sketch.Sampling.spread_budget
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.spread_budget
#check BGT.Gap.Power.Rotations.Sketch.Sampling.spread_law
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.spread_law
#check BGT.Gap.Power.Rotations.Sketch.Sampling.spreading
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.spreading
#check BGT.Gap.Power.Rotations.Sketch.Sampling.avg_mono
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.avg_mono
#check BGT.Gap.Power.Rotations.Sketch.Sampling.avg_switch
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.avg_switch
#check BGT.Gap.Power.Rotations.Sketch.Sampling.beam_cap
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.beam_cap
#check BGT.Gap.Power.Rotations.Sketch.Sampling.beam_scale
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.beam_scale
#check BGT.Gap.Power.Rotations.Sketch.Sampling.beam_unit
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.beam_unit
#check BGT.Gap.Power.Rotations.Sketch.Sampling.beam_update
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.beam_update
#check BGT.Gap.Power.Rotations.Sketch.Sampling.spread_finish
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.spread_finish
#check BGT.Gap.Power.Rotations.Sketch.Sampling.spread_jump
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.spread_jump
#check BGT.Gap.Power.Rotations.Sketch.Sampling.restart_eval
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.restart_eval
#check BGT.Gap.Power.Rotations.Sketch.Sampling.restart_ne
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.restart_ne
#check BGT.Gap.Power.Rotations.Sketch.Sampling.restart_pos
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.restart_pos
#check BGT.Gap.Power.Rotations.Sketch.Sampling.restarted_mean
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.restarted_mean
#check BGT.Gap.Power.Rotations.Sketch.Sampling.restarted_short
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.restarted_short
#check BGT.Gap.Power.Rotations.Sketch.Sampling.spread_length
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.spread_length
#check BGT.Gap.Power.Rotations.Sketch.Sampling.spread_letters
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.spread_letters
#check BGT.Gap.Power.Rotations.Sketch.Sampling.mirror_move
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.mirror_move
#check BGT.Gap.Power.Rotations.Sketch.Sampling.mirror_split
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.mirror_split
#check BGT.Gap.Power.Rotations.Sketch.Sampling.mirror_test
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.mirror_test
#check BGT.Gap.Power.Rotations.Sketch.Sampling.SpreadData.mixing
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.SpreadData.mixing
#check BGT.Gap.Power.Rotations.Sketch.Sampling.mix_reverse
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.mix_reverse
#check BGT.Gap.Power.Rotations.Sketch.Sampling.spread_columns
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.spread_columns
#check BGT.Gap.Power.Rotations.Sketch.Sampling.spread_step
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.spread_step
#check BGT.Gap.Power.Rotations.Sketch.Sampling.restart_decay
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.restart_decay
#check BGT.Gap.Power.Rotations.Sketch.Sampling.restart_length
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.restart_length
#check BGT.Gap.Power.Rotations.Sketch.Sampling.restart_small
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.restart_small
#check BGT.Gap.Power.Rotations.Sketch.Sampling.SpreadData.peak
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.SpreadData.peak
#check BGT.Gap.Power.Rotations.Sketch.Sampling.SpreadData.peak_at
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.SpreadData.peak_at
#check BGT.Gap.Power.Rotations.Sketch.Sampling.ready_spreading
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.ready_spreading
#check BGT.Gap.Power.Rotations.Sketch.Sampling.compressed_fibre
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.compressed_fibre
#check BGT.Gap.Power.Rotations.Sketch.Sampling.spread_fibre
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.spread_fibre
#check BGT.Gap.Power.Rotations.Sketch.Sampling.SpreadData.fall
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.SpreadData.fall
#check BGT.Gap.Power.Rotations.Sketch.Sampling.SpreadData.iterate
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.SpreadData.iterate
#check BGT.Gap.Power.Rotations.Sketch.Sampling.start_short
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.start_short
#check BGT.Gap.Power.Rotations.Sketch.Sampling.spread_rise
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.spread_rise
#check BGT.Gap.Power.Rotations.Sketch.Sampling.beam_lip
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.beam_lip
#check BGT.Gap.Power.Rotations.Sketch.Sampling.spread_contraction
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.spread_contraction
#check BGT.Gap.Power.Rotations.Sketch.Sampling.spread_lip
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.spread_lip
#check BGT.Gap.Power.Rotations.Sketch.Sampling.spread_move
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.spread_move
#check BGT.Gap.Power.Rotations.Sketch.Sampling.little_tail
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.little_tail
#check BGT.Gap.Power.Rotations.Sketch.Sampling.twin_norm
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.twin_norm
#check BGT.Gap.Power.Rotations.Sketch.Sampling.twin_small
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.twin_small
#check BGT.Gap.Power.Rotations.Sketch.opening_edge
#print axioms BGT.Gap.Power.Rotations.Sketch.opening_edge
#check BGT.Gap.Power.Rotations.Sketch.gap_sharp
#print axioms BGT.Gap.Power.Rotations.Sketch.gap_sharp
#check BGT.Gap.Power.Rotations.Sketch.make_payment
#print axioms BGT.Gap.Power.Rotations.Sketch.make_payment
#check BGT.Gap.Power.Rotations.Sketch.pilot_compare
#print axioms BGT.Gap.Power.Rotations.Sketch.pilot_compare
#check BGT.Gap.Power.Rotations.Sketch.pilot_payment
#print axioms BGT.Gap.Power.Rotations.Sketch.pilot_payment
#check BGT.Gap.Power.Rotations.Sketch.pilot_scale
#print axioms BGT.Gap.Power.Rotations.Sketch.pilot_scale
#check BGT.Gap.Power.Rotations.Sketch.Disc.Light.allowance
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.Light.allowance
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.shadows_weighted
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.shadows_weighted
#check BGT.Gap.Power.Rotations.Sketch.balanced_allowance
#print axioms BGT.Gap.Power.Rotations.Sketch.balanced_allowance
#check BGT.Gap.Power.Rotations.Sketch.shadows_pairs_weighted
#print axioms BGT.Gap.Power.Rotations.Sketch.shadows_pairs_weighted
#check BGT.Gap.Power.Rotations.Sketch.PlaneBounds.weightedSelection
#print axioms BGT.Gap.Power.Rotations.Sketch.PlaneBounds.weightedSelection
#check BGT.Gap.Power.Rotations.Sketch.early_payment
#print axioms BGT.Gap.Power.Rotations.Sketch.early_payment
#check BGT.Gap.Power.Rotations.Sketch.ordinary_payment
#print axioms BGT.Gap.Power.Rotations.Sketch.ordinary_payment
#check BGT.Gap.Power.Rotations.Sketch.window_edge
#print axioms BGT.Gap.Power.Rotations.Sketch.window_edge
#check BGT.Gap.Power.adjusted_pack
#print axioms BGT.Gap.Power.adjusted_pack
#check BGT.Gap.Power.Rotations.Sketch.screen_arithmetic_OpeningFamily
#print axioms BGT.Gap.Power.Rotations.Sketch.screen_arithmetic_OpeningFamily
#check BGT.Gap.Power.Rotations.Sketch.gap_window_room
#print axioms BGT.Gap.Power.Rotations.Sketch.gap_window_room
#check BGT.Gap.Power.Rotations.Sketch.gap_threshold_room
#print axioms BGT.Gap.Power.Rotations.Sketch.gap_threshold_room
#check BGT.Gap.Power.Rotations.Sketch.screen_arithmetic_CheapScreen
#print axioms BGT.Gap.Power.Rotations.Sketch.screen_arithmetic_CheapScreen
#check BGT.Gap.Power.Rotations.splitAt_eq
#print axioms BGT.Gap.Power.Rotations.splitAt_eq
#check BGT.Gap.Power.Rotations.Sketch.PackingRange.rotation
#print axioms BGT.Gap.Power.Rotations.Sketch.PackingRange.rotation
#check BGT.Gap.Power.Rotations.Sketch.Sampling.spread_mix_room
#print axioms BGT.Gap.Power.Rotations.Sketch.Sampling.spread_mix_room
#check BGT.Gap.Power.Rotations.Sketch.window_length
#print axioms BGT.Gap.Power.Rotations.Sketch.window_length
#check BGT.Gap.Power.Rotations.Sketch.window_split
#print axioms BGT.Gap.Power.Rotations.Sketch.window_split
#check BGT.Gap.Power.Rotations.Sketch.Gather.mono
#print axioms BGT.Gap.Power.Rotations.Sketch.Gather.mono
#check BGT.Gap.Power.Rotations.Sketch.Motion.pair
#print axioms BGT.Gap.Power.Rotations.Sketch.Motion.pair
#check BGT.Gap.Power.Rotations.Sketch.near_pair
#print axioms BGT.Gap.Power.Rotations.Sketch.near_pair
#check BGT.Gap.Power.Rotations.Sketch.Gather.lower
#print axioms BGT.Gap.Power.Rotations.Sketch.Gather.lower
#check BGT.Gap.Power.Rotations.Sketch.KernelBudget.step
#print axioms BGT.Gap.Power.Rotations.Sketch.KernelBudget.step
#check BGT.Gap.Power.Rotations.Sketch.SparseWords.join
#print axioms BGT.Gap.Power.Rotations.Sketch.SparseWords.join
#check BGT.Gap.Power.Rotations.Sketch.gather_leaf
#print axioms BGT.Gap.Power.Rotations.Sketch.gather_leaf
#check BGT.Gap.Power.Rotations.Sketch.shadow_leaf
#print axioms BGT.Gap.Power.Rotations.Sketch.shadow_leaf
#check BGT.Gap.Power.Rotations.Sketch.kernel_budget
#print axioms BGT.Gap.Power.Rotations.Sketch.kernel_budget
#check BGT.Gap.Power.Rotations.Sketch.order_kernel_cost
#print axioms BGT.Gap.Power.Rotations.Sketch.order_kernel_cost
#check BGT.Gap.Power.Rotations.Sketch.order_kernel_probe
#print axioms BGT.Gap.Power.Rotations.Sketch.order_kernel_probe
#check BGT.Gap.Power.Rotations.Sketch.leaf_cardinality
#print axioms BGT.Gap.Power.Rotations.Sketch.leaf_cardinality
#check BGT.Gap.Power.Rotations.Sketch.restore_tree_pay
#print axioms BGT.Gap.Power.Rotations.Sketch.restore_tree_pay
#check BGT.Gap.Power.Rotations.Sketch.tree_accuracy
#print axioms BGT.Gap.Power.Rotations.Sketch.tree_accuracy
#check BGT.Gap.Power.Rotations.Sketch.tree_duration
#print axioms BGT.Gap.Power.Rotations.Sketch.tree_duration
#check BGT.Gap.Power.Rotations.Sketch.KernelBudget.tree
#print axioms BGT.Gap.Power.Rotations.Sketch.KernelBudget.tree
#check BGT.Gap.Power.Rotations.Sketch.kernel_union
#print axioms BGT.Gap.Power.Rotations.Sketch.kernel_union
#check BGT.Gap.Power.Rotations.Sketch.cross_eq
#print axioms BGT.Gap.Power.Rotations.Sketch.cross_eq
#check BGT.Gap.Power.Rotations.Sketch.cross_near
#print axioms BGT.Gap.Power.Rotations.Sketch.cross_near
#check BGT.Gap.Power.Rotations.Sketch.cross_score
#print axioms BGT.Gap.Power.Rotations.Sketch.cross_score
#check BGT.Gap.Power.Rotations.Sketch.cross_sub
#print axioms BGT.Gap.Power.Rotations.Sketch.cross_sub
#check BGT.Gap.Power.Rotations.Sketch.OrthogonalRows.left_cost
#print axioms BGT.Gap.Power.Rotations.Sketch.OrthogonalRows.left_cost
#check BGT.Gap.Power.Rotations.Sketch.OrthogonalRows.not_commuting
#print axioms BGT.Gap.Power.Rotations.Sketch.OrthogonalRows.not_commuting
#check BGT.Gap.Power.Rotations.Sketch.OrthogonalRows.right_cost
#print axioms BGT.Gap.Power.Rotations.Sketch.OrthogonalRows.right_cost
#check BGT.Gap.Power.Rotations.Sketch.short_orthogonal_sum
#print axioms BGT.Gap.Power.Rotations.Sketch.short_orthogonal_sum
#check BGT.Gap.Power.Rotations.Sketch.ProbeCost.commutes
#print axioms BGT.Gap.Power.Rotations.Sketch.ProbeCost.commutes
#check BGT.Gap.Power.Rotations.Sketch.SparseWords.grow
#print axioms BGT.Gap.Power.Rotations.Sketch.SparseWords.grow
#check BGT.Gap.Power.Rotations.Sketch.commutator_cut
#print axioms BGT.Gap.Power.Rotations.Sketch.commutator_cut
#check BGT.Gap.Power.Rotations.Sketch.rectOp_adj
#print axioms BGT.Gap.Power.Rotations.Sketch.rectOp_adj
#check BGT.Gap.Power.Rotations.Sketch.rectOp_inner
#print axioms BGT.Gap.Power.Rotations.Sketch.rectOp_inner
#check BGT.Gap.Power.Rotations.Sketch.rectOp_mul
#print axioms BGT.Gap.Power.Rotations.Sketch.rectOp_mul
#check BGT.Gap.Power.Rotations.Sketch.rectOp_pure
#print axioms BGT.Gap.Power.Rotations.Sketch.rectOp_pure
#check BGT.Gap.Power.Rotations.Sketch.rectOp_trace
#print axioms BGT.Gap.Power.Rotations.Sketch.rectOp_trace
#check BGT.Gap.Power.Rotations.Sketch.rectOp_vec
#print axioms BGT.Gap.Power.Rotations.Sketch.rectOp_vec
#check BGT.Gap.Power.Rotations.Sketch.SmallAverages.conflict
#print axioms BGT.Gap.Power.Rotations.Sketch.SmallAverages.conflict
#check BGT.Gap.Power.Rotations.Sketch.SmallAverages.rows
#print axioms BGT.Gap.Power.Rotations.Sketch.SmallAverages.rows
#check BGT.Gap.Power.Rotations.Sketch.initial_cover
#print axioms BGT.Gap.Power.Rotations.Sketch.initial_cover
#check BGT.Gap.Power.Rotations.Sketch.pilot_fine
#print axioms BGT.Gap.Power.Rotations.Sketch.pilot_fine
#check BGT.Gap.Power.Rotations.Sketch.high_lift
#print axioms BGT.Gap.Power.Rotations.Sketch.high_lift
#check BGT.Gap.Power.Rotations.Sketch.low_row_mean
#print axioms BGT.Gap.Power.Rotations.Sketch.low_row_mean
#check BGT.Gap.Power.Rotations.Sketch.mean_by_rows
#print axioms BGT.Gap.Power.Rotations.Sketch.mean_by_rows
#check BGT.Gap.Power.Rotations.Sketch.PlaneBounds.row_count
#print axioms BGT.Gap.Power.Rotations.Sketch.PlaneBounds.row_count
#check BGT.Gap.Power.Rotations.Sketch.PlaneBounds.sparse
#print axioms BGT.Gap.Power.Rotations.Sketch.PlaneBounds.sparse
#check BGT.Gap.Power.Rotations.Sketch.SmallAverages.at_centre
#print axioms BGT.Gap.Power.Rotations.Sketch.SmallAverages.at_centre
#check BGT.Gap.Power.Rotations.Sketch.SmallAverages.project
#print axioms BGT.Gap.Power.Rotations.Sketch.SmallAverages.project
#check BGT.Gap.Power.Rotations.Sketch.reserveLevel
#print axioms BGT.Gap.Power.Rotations.Sketch.reserveLevel
#check BGT.Gap.Power.Rotations.Sketch.mass_fits
#print axioms BGT.Gap.Power.Rotations.Sketch.mass_fits
#check BGT.Gap.Power.Rotations.Sketch.mass_scale_floor
#print axioms BGT.Gap.Power.Rotations.Sketch.mass_scale_floor
#check BGT.Gap.Power.Rotations.Sketch.ActiveFamily.blend
#print axioms BGT.Gap.Power.Rotations.Sketch.ActiveFamily.blend
#check BGT.Gap.Power.Rotations.Sketch.ActiveFamily.smooth
#print axioms BGT.Gap.Power.Rotations.Sketch.ActiveFamily.smooth
#check BGT.Gap.Power.Rotations.Sketch.final_flat
#print axioms BGT.Gap.Power.Rotations.Sketch.final_flat
#check BGT.Gap.Power.Rotations.Sketch.final_split_cost
#print axioms BGT.Gap.Power.Rotations.Sketch.final_split_cost
#check BGT.Gap.Power.Rotations.Sketch.final_split_square
#print axioms BGT.Gap.Power.Rotations.Sketch.final_split_square
#check BGT.Gap.Power.Rotations.Sketch.GoodColumns.across
#print axioms BGT.Gap.Power.Rotations.Sketch.GoodColumns.across
#check BGT.Gap.Power.Rotations.Sketch.GoodColumns.compare
#print axioms BGT.Gap.Power.Rotations.Sketch.GoodColumns.compare
#check BGT.Gap.Power.Rotations.Sketch.GoodColumns.at_unit
#print axioms BGT.Gap.Power.Rotations.Sketch.GoodColumns.at_unit
#check BGT.Gap.Power.Rotations.Sketch.GoodColumns.fit
#print axioms BGT.Gap.Power.Rotations.Sketch.GoodColumns.fit
#check BGT.Gap.Power.Rotations.Sketch.LineScalar.project
#print axioms BGT.Gap.Power.Rotations.Sketch.LineScalar.project
#check BGT.Gap.Power.Rotations.Sketch.LineScalar.mem
#print axioms BGT.Gap.Power.Rotations.Sketch.LineScalar.mem
#check BGT.Gap.Power.Rotations.Sketch.LineScalar.norm_at
#print axioms BGT.Gap.Power.Rotations.Sketch.LineScalar.norm_at
#check BGT.Gap.Power.Rotations.Sketch.LineScalar.sub
#print axioms BGT.Gap.Power.Rotations.Sketch.LineScalar.sub
#check BGT.Gap.Power.Rotations.Sketch.line_scalar
#print axioms BGT.Gap.Power.Rotations.Sketch.line_scalar
#check BGT.Gap.Power.Rotations.Sketch.GoodColumns.scalar
#print axioms BGT.Gap.Power.Rotations.Sketch.GoodColumns.scalar
#check BGT.Gap.Power.Rotations.Sketch.SliceNorm.of_unit
#print axioms BGT.Gap.Power.Rotations.Sketch.SliceNorm.of_unit
#check BGT.Gap.Power.Rotations.Sketch.field_in_slice
#print axioms BGT.Gap.Power.Rotations.Sketch.field_in_slice
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.clipped_trace
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.clipped_trace
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.loud_quality
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.loud_quality
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.quiet_powers
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.quiet_powers
#check BGT.Gap.Power.Rotations.Sketch.SliceFit.gram
#print axioms BGT.Gap.Power.Rotations.Sketch.SliceFit.gram
#check BGT.Gap.Power.Rotations.Sketch.SliceFit.off_line
#print axioms BGT.Gap.Power.Rotations.Sketch.SliceFit.off_line
#check BGT.Gap.Power.Rotations.Sketch.NearOn.align_scale
#print axioms BGT.Gap.Power.Rotations.Sketch.NearOn.align_scale
#check BGT.Gap.Power.Rotations.Sketch.NearOn.compare_scale
#print axioms BGT.Gap.Power.Rotations.Sketch.NearOn.compare_scale
#check BGT.Gap.Power.Rotations.Sketch.SliceFit.shift
#print axioms BGT.Gap.Power.Rotations.Sketch.SliceFit.shift
#check BGT.Gap.Power.Rotations.Sketch.line_of_scale
#print axioms BGT.Gap.Power.Rotations.Sketch.line_of_scale
#check BGT.Gap.Power.Rotations.Sketch.averaged_norm
#print axioms BGT.Gap.Power.Rotations.Sketch.averaged_norm
#check BGT.Gap.Power.Rotations.Sketch.averaged_scale
#print axioms BGT.Gap.Power.Rotations.Sketch.averaged_scale
#check BGT.Gap.Power.Rotations.Sketch.averaged_slice
#print axioms BGT.Gap.Power.Rotations.Sketch.averaged_slice
#check BGT.Gap.Power.Rotations.Sketch.plus_fixed
#print axioms BGT.Gap.Power.Rotations.Sketch.plus_fixed
#check BGT.Gap.Power.Rotations.Sketch.plus_reject
#print axioms BGT.Gap.Power.Rotations.Sketch.plus_reject
#check BGT.Gap.Power.Rotations.Sketch.Design.slice_data
#print axioms BGT.Gap.Power.Rotations.Sketch.Design.slice_data
#check BGT.Gap.Power.Rotations.Sketch.slice_base
#print axioms BGT.Gap.Power.Rotations.Sketch.slice_base
#check BGT.Gap.Power.Rotations.Sketch.SliceNorm.add
#print axioms BGT.Gap.Power.Rotations.Sketch.SliceNorm.add
#check BGT.Gap.Power.Rotations.Sketch.SliceNorm.bound
#print axioms BGT.Gap.Power.Rotations.Sketch.SliceNorm.bound
#check BGT.Gap.Power.Rotations.Sketch.SliceNorm.flip
#print axioms BGT.Gap.Power.Rotations.Sketch.SliceNorm.flip
#check BGT.Gap.Power.Rotations.Sketch.SliceNorm.mono
#print axioms BGT.Gap.Power.Rotations.Sketch.SliceNorm.mono
#check BGT.Gap.Power.Rotations.Sketch.SliceNorm.mul
#print axioms BGT.Gap.Power.Rotations.Sketch.SliceNorm.mul
#check BGT.Gap.Power.Rotations.Sketch.SliceNorm.on_right
#print axioms BGT.Gap.Power.Rotations.Sketch.SliceNorm.on_right
#check BGT.Gap.Power.Rotations.Sketch.SliceNorm.sub
#print axioms BGT.Gap.Power.Rotations.Sketch.SliceNorm.sub
#check BGT.Gap.Power.Rotations.Sketch.SliceNorm.unit
#print axioms BGT.Gap.Power.Rotations.Sketch.SliceNorm.unit
#check BGT.Gap.Power.Rotations.Sketch.Design.slice_cap
#print axioms BGT.Gap.Power.Rotations.Sketch.Design.slice_cap
#check BGT.Gap.Power.Rotations.Sketch.slice_digit_window
#print axioms BGT.Gap.Power.Rotations.Sketch.slice_digit_window
#check BGT.Gap.Power.Rotations.Sketch.Design.slice_common
#print axioms BGT.Gap.Power.Rotations.Sketch.Design.slice_common
#check BGT.Gap.Power.Rotations.Sketch.GoodColumns.complex_fit
#print axioms BGT.Gap.Power.Rotations.Sketch.GoodColumns.complex_fit
#check BGT.Gap.Power.Rotations.Sketch.scale_comm
#print axioms BGT.Gap.Power.Rotations.Sketch.scale_comm
#check BGT.Gap.Power.Rotations.Sketch.scale_in_line
#print axioms BGT.Gap.Power.Rotations.Sketch.scale_in_line
#check BGT.Gap.Power.Rotations.Sketch.scale_j
#print axioms BGT.Gap.Power.Rotations.Sketch.scale_j
#check BGT.Gap.Power.Rotations.Sketch.scale_stable
#print axioms BGT.Gap.Power.Rotations.Sketch.scale_stable
#check BGT.Gap.Power.Rotations.Sketch.SliceRoom.pair
#print axioms BGT.Gap.Power.Rotations.Sketch.SliceRoom.pair
#check BGT.Gap.Power.Rotations.Sketch.ConjugateFit.base
#print axioms BGT.Gap.Power.Rotations.Sketch.ConjugateFit.base
#check BGT.Gap.Power.Rotations.Sketch.ConjugateFit.orbit
#print axioms BGT.Gap.Power.Rotations.Sketch.ConjugateFit.orbit
#check BGT.Gap.Power.Rotations.Sketch.ConjugateFit.small
#print axioms BGT.Gap.Power.Rotations.Sketch.ConjugateFit.small
#check BGT.Gap.Power.Rotations.Sketch.pulse_conjugate
#print axioms BGT.Gap.Power.Rotations.Sketch.pulse_conjugate
#check BGT.Gap.Power.Rotations.Sketch.pulse_short
#print axioms BGT.Gap.Power.Rotations.Sketch.pulse_short
#check BGT.Gap.Power.Rotations.Sketch.PulseData.relative_control
#print axioms BGT.Gap.Power.Rotations.Sketch.PulseData.relative_control
#check BGT.Gap.Power.Rotations.Sketch.PulseData.relative_fit
#print axioms BGT.Gap.Power.Rotations.Sketch.PulseData.relative_fit
#check BGT.Gap.Power.Rotations.Sketch.slice_digits
#print axioms BGT.Gap.Power.Rotations.Sketch.slice_digits
#check BGT.Gap.Power.Rotations.Sketch.slice_span
#print axioms BGT.Gap.Power.Rotations.Sketch.slice_span
#check BGT.Gap.Power.Rotations.Sketch.CornerEntry.add
#print axioms BGT.Gap.Power.Rotations.Sketch.CornerEntry.add
#check BGT.Gap.Power.Rotations.Sketch.CornerEntry.mono
#print axioms BGT.Gap.Power.Rotations.Sketch.CornerEntry.mono
#check BGT.Gap.Power.Rotations.Sketch.CornerEntry.product
#print axioms BGT.Gap.Power.Rotations.Sketch.CornerEntry.product
#check BGT.Gap.Power.Rotations.Sketch.CornerEntry.right
#print axioms BGT.Gap.Power.Rotations.Sketch.CornerEntry.right
#check BGT.Gap.Power.Rotations.Sketch.CornerEntry.sub
#print axioms BGT.Gap.Power.Rotations.Sketch.CornerEntry.sub
#check BGT.Gap.Power.Rotations.Sketch.CornerEntry.unit
#print axioms BGT.Gap.Power.Rotations.Sketch.CornerEntry.unit
#check BGT.Gap.Power.Rotations.Sketch.SliceRoom.excludes
#print axioms BGT.Gap.Power.Rotations.Sketch.SliceRoom.excludes
#check BGT.Gap.Power.Rotations.Sketch.relative_fourth
#print axioms BGT.Gap.Power.Rotations.Sketch.relative_fourth
#check BGT.Gap.Power.Rotations.Sketch.SliceOrbit.estimate
#print axioms BGT.Gap.Power.Rotations.Sketch.SliceOrbit.estimate
#check BGT.Gap.Power.Rotations.Sketch.gram_relative
#print axioms BGT.Gap.Power.Rotations.Sketch.gram_relative
#check BGT.Gap.Power.Rotations.Sketch.slice_iteration
#print axioms BGT.Gap.Power.Rotations.Sketch.slice_iteration
#check BGT.Gap.Power.Rotations.Sketch.SliceJet.extend
#print axioms BGT.Gap.Power.Rotations.Sketch.SliceJet.extend
#check BGT.Gap.Power.Rotations.Sketch.SliceJet.mul
#print axioms BGT.Gap.Power.Rotations.Sketch.SliceJet.mul
#check BGT.Gap.Power.Rotations.Sketch.SliceJet.pow
#print axioms BGT.Gap.Power.Rotations.Sketch.SliceJet.pow
#check BGT.Gap.Power.Rotations.Sketch.slice_letter
#print axioms BGT.Gap.Power.Rotations.Sketch.slice_letter
#check BGT.Gap.Power.Rotations.Sketch.slice_one
#print axioms BGT.Gap.Power.Rotations.Sketch.slice_one
#check BGT.Gap.Power.Rotations.Sketch.SliceFit.commutator
#print axioms BGT.Gap.Power.Rotations.Sketch.SliceFit.commutator
#check BGT.Gap.Power.Rotations.Sketch.SliceFit.delta
#print axioms BGT.Gap.Power.Rotations.Sketch.SliceFit.delta
#check BGT.Gap.Power.Rotations.Sketch.SliceFit.lie
#print axioms BGT.Gap.Power.Rotations.Sketch.SliceFit.lie
#check BGT.Gap.Power.Rotations.Sketch.SliceFit.lie_corner
#print axioms BGT.Gap.Power.Rotations.Sketch.SliceFit.lie_corner
#check BGT.Gap.Power.Rotations.Sketch.SliceFit.lie_star
#print axioms BGT.Gap.Power.Rotations.Sketch.SliceFit.lie_star
#check BGT.Gap.Power.Rotations.Sketch.SliceFit.star
#print axioms BGT.Gap.Power.Rotations.Sketch.SliceFit.star
#check BGT.Gap.Power.Rotations.Sketch.SliceLimit.valid
#print axioms BGT.Gap.Power.Rotations.Sketch.SliceLimit.valid
#check BGT.Gap.Power.Rotations.Sketch.GoodColumns.fit_rotation
#print axioms BGT.Gap.Power.Rotations.Sketch.GoodColumns.fit_rotation
#check BGT.Gap.Power.Rotations.Sketch.SliceFit.inverse
#print axioms BGT.Gap.Power.Rotations.Sketch.SliceFit.inverse
#check BGT.Gap.Power.Rotations.Sketch.offset_adjoint
#print axioms BGT.Gap.Power.Rotations.Sketch.offset_adjoint
#check BGT.Gap.Power.Rotations.Sketch.offset_comm
#print axioms BGT.Gap.Power.Rotations.Sketch.offset_comm
#check BGT.Gap.Power.Rotations.Sketch.offset_normal
#print axioms BGT.Gap.Power.Rotations.Sketch.offset_normal
#check BGT.Gap.Power.Rotations.Sketch.scalar_normal
#print axioms BGT.Gap.Power.Rotations.Sketch.scalar_normal
#check BGT.Gap.Power.Rotations.Sketch.good_displacement
#print axioms BGT.Gap.Power.Rotations.Sketch.good_displacement
#check BGT.Gap.Power.Rotations.Sketch.rotated_restriction
#print axioms BGT.Gap.Power.Rotations.Sketch.rotated_restriction
#check BGT.Gap.Power.Rotations.Sketch.scalar_plane
#print axioms BGT.Gap.Power.Rotations.Sketch.scalar_plane
#check BGT.Gap.Power.Rotations.Sketch.cut_joint
#print axioms BGT.Gap.Power.Rotations.Sketch.cut_joint
#check BGT.Gap.Power.Rotations.Sketch.SliceNorm.cross
#print axioms BGT.Gap.Power.Rotations.Sketch.SliceNorm.cross
#check BGT.Gap.Power.Rotations.Sketch.SliceNorm.restrict
#print axioms BGT.Gap.Power.Rotations.Sketch.SliceNorm.restrict
#check BGT.Gap.Power.Rotations.Sketch.innerCorner_add
#print axioms BGT.Gap.Power.Rotations.Sketch.innerCorner_add
#check BGT.Gap.Power.Rotations.Sketch.innerCorner_norm
#print axioms BGT.Gap.Power.Rotations.Sketch.innerCorner_norm
#check BGT.Gap.Power.Rotations.Sketch.innerCorner_sub
#print axioms BGT.Gap.Power.Rotations.Sketch.innerCorner_sub
#check BGT.Gap.Power.Rotations.Sketch.CornerEntry.times_inverse
#print axioms BGT.Gap.Power.Rotations.Sketch.CornerEntry.times_inverse
#check BGT.Gap.Power.Rotations.Sketch.SliceFit.cubic
#print axioms BGT.Gap.Power.Rotations.Sketch.SliceFit.cubic
#check BGT.Gap.Power.Rotations.Sketch.relative_slice_rigidity
#print axioms BGT.Gap.Power.Rotations.Sketch.relative_slice_rigidity
#check BGT.Gap.Power.Rotations.Sketch.restricted_displacement
#print axioms BGT.Gap.Power.Rotations.Sketch.restricted_displacement
#check BGT.Gap.Power.Rotations.Sketch.slice_digit_room
#print axioms BGT.Gap.Power.Rotations.Sketch.slice_digit_room
#check BGT.Gap.Power.Rotations.Sketch.slice_entry_cost
#print axioms BGT.Gap.Power.Rotations.Sketch.slice_entry_cost
#check BGT.Gap.Power.Rotations.Sketch.slice_precision
#print axioms BGT.Gap.Power.Rotations.Sketch.slice_precision
#check BGT.Gap.Power.Rotations.Sketch.slice_central
#print axioms BGT.Gap.Power.Rotations.Sketch.slice_central
#check BGT.Gap.Power.Rotations.Sketch.slice_conj_charge
#print axioms BGT.Gap.Power.Rotations.Sketch.slice_conj_charge
#check BGT.Gap.Power.Rotations.Sketch.slice_offset_shift
#print axioms BGT.Gap.Power.Rotations.Sketch.slice_offset_shift
#check BGT.Gap.Power.Rotations.Sketch.slice_size
#print axioms BGT.Gap.Power.Rotations.Sketch.slice_size
#check BGT.Gap.Power.Rotations.Sketch.slice_slots
#print axioms BGT.Gap.Power.Rotations.Sketch.slice_slots
#check BGT.Gap.Power.Rotations.Sketch.slice_smoothing_charge
#print axioms BGT.Gap.Power.Rotations.Sketch.slice_smoothing_charge
#check BGT.Gap.Power.Rotations.Sketch.joint_scalar
#print axioms BGT.Gap.Power.Rotations.Sketch.joint_scalar
#check BGT.Gap.Power.Rotations.Sketch.side_member
#print axioms BGT.Gap.Power.Rotations.Sketch.side_member
#check BGT.Gap.Power.Rotations.Sketch.side_rank
#print axioms BGT.Gap.Power.Rotations.Sketch.side_rank
#check BGT.Gap.Power.Rotations.Sketch.side_restore
#print axioms BGT.Gap.Power.Rotations.Sketch.side_restore
#check BGT.Gap.Power.Rotations.Sketch.SliceJet.apart
#print axioms BGT.Gap.Power.Rotations.Sketch.SliceJet.apart
#check BGT.Gap.Power.Rotations.Sketch.SliceTable.apart
#print axioms BGT.Gap.Power.Rotations.Sketch.SliceTable.apart
#check BGT.Gap.Power.Rotations.Sketch.SliceTable.step
#print axioms BGT.Gap.Power.Rotations.Sketch.SliceTable.step
#check BGT.Gap.Power.Rotations.Sketch.slice_digit
#print axioms BGT.Gap.Power.Rotations.Sketch.slice_digit
#check BGT.Gap.Power.Rotations.Sketch.slice_dimension
#print axioms BGT.Gap.Power.Rotations.Sketch.slice_dimension
#check BGT.Gap.Power.Rotations.Sketch.slice_poly
#print axioms BGT.Gap.Power.Rotations.Sketch.slice_poly
#check BGT.Gap.Power.Rotations.Sketch.slice_tower
#print axioms BGT.Gap.Power.Rotations.Sketch.slice_tower
#check BGT.Gap.Power.Rotations.Sketch.slice_uncertainty
#print axioms BGT.Gap.Power.Rotations.Sketch.slice_uncertainty
#check BGT.Gap.Power.Rotations.Sketch.Design.slice_limit
#print axioms BGT.Gap.Power.Rotations.Sketch.Design.slice_limit
#check BGT.Gap.Power.Rotations.Sketch.slice_horizon
#print axioms BGT.Gap.Power.Rotations.Sketch.slice_horizon
#check BGT.Gap.Power.Rotations.Sketch.Design.slice_word
#print axioms BGT.Gap.Power.Rotations.Sketch.Design.slice_word
#check BGT.Gap.Power.Rotations.Sketch.slice_span_bound
#print axioms BGT.Gap.Power.Rotations.Sketch.slice_span_bound
#check BGT.Gap.Power.Rotations.Sketch.MatchWord.adjust
#print axioms BGT.Gap.Power.Rotations.Sketch.MatchWord.adjust
#check BGT.Gap.Power.Rotations.Sketch.adjusted_injective
#print axioms BGT.Gap.Power.Rotations.Sketch.adjusted_injective
#check BGT.Gap.Power.Rotations.Sketch.all_chunks_actual
#print axioms BGT.Gap.Power.Rotations.Sketch.all_chunks_actual
#check BGT.Gap.Power.Rotations.Sketch.allAxes_close
#print axioms BGT.Gap.Power.Rotations.Sketch.allAxes_close
#check BGT.Gap.Power.Rotations.Sketch.terminal_columns
#print axioms BGT.Gap.Power.Rotations.Sketch.terminal_columns
#check BGT.Gap.Power.Rotations.Sketch.adjusted_alphabet
#print axioms BGT.Gap.Power.Rotations.Sketch.adjusted_alphabet
#check BGT.Gap.Power.Rotations.Sketch.termE_gain
#print axioms BGT.Gap.Power.Rotations.Sketch.termE_gain
#check BGT.Gap.Power.Rotations.Sketch.termE_mono
#print axioms BGT.Gap.Power.Rotations.Sketch.termE_mono
#check BGT.Gap.Power.Rotations.Sketch.termE_pos
#print axioms BGT.Gap.Power.Rotations.Sketch.termE_pos
#check BGT.Gap.Power.Rotations.Sketch.termE_power
#print axioms BGT.Gap.Power.Rotations.Sketch.termE_power
#check BGT.Gap.Power.Rotations.Sketch.terminal_count
#print axioms BGT.Gap.Power.Rotations.Sketch.terminal_count
#check BGT.Gap.Power.Rotations.Sketch.terminal_inter
#print axioms BGT.Gap.Power.Rotations.Sketch.terminal_inter
#check BGT.Gap.Power.Rotations.Sketch.terminal_metric
#print axioms BGT.Gap.Power.Rotations.Sketch.terminal_metric
#check BGT.Gap.Power.Rotations.Sketch.Both.distance
#print axioms BGT.Gap.Power.Rotations.Sketch.Both.distance
#check BGT.Gap.Power.Rotations.Sketch.Both.inv
#print axioms BGT.Gap.Power.Rotations.Sketch.Both.inv
#check BGT.Gap.Power.Rotations.Sketch.Both.mono
#print axioms BGT.Gap.Power.Rotations.Sketch.Both.mono
#check BGT.Gap.Power.Rotations.Sketch.Both.mul
#print axioms BGT.Gap.Power.Rotations.Sketch.Both.mul
#check BGT.Gap.Power.Rotations.Sketch.Both.one
#print axioms BGT.Gap.Power.Rotations.Sketch.Both.one
#check BGT.Gap.Power.Rotations.Sketch.main_distance
#print axioms BGT.Gap.Power.Rotations.Sketch.main_distance
#check BGT.Gap.Power.Rotations.Sketch.terminal_bundle
#print axioms BGT.Gap.Power.Rotations.Sketch.terminal_bundle
#check BGT.Gap.Power.Rotations.Sketch.TerminalScalar.main_ce
#print axioms BGT.Gap.Power.Rotations.Sketch.TerminalScalar.main_ce
#check BGT.Gap.Power.Rotations.Sketch.terminal_chain
#print axioms BGT.Gap.Power.Rotations.Sketch.terminal_chain
#check BGT.Gap.Power.Rotations.Sketch.terminal_window
#print axioms BGT.Gap.Power.Rotations.Sketch.terminal_window
#check BGT.Gap.Power.Rotations.Sketch.terminal_chunks
#print axioms BGT.Gap.Power.Rotations.Sketch.terminal_chunks
#check BGT.Gap.Power.Rotations.Sketch.first_clock
#print axioms BGT.Gap.Power.Rotations.Sketch.first_clock
#check BGT.Gap.Power.Rotations.Sketch.first_errors
#print axioms BGT.Gap.Power.Rotations.Sketch.first_errors
#check BGT.Gap.Power.Rotations.Sketch.first_turn_le
#print axioms BGT.Gap.Power.Rotations.Sketch.first_turn_le
#check BGT.Gap.Power.Rotations.Sketch.half_action
#print axioms BGT.Gap.Power.Rotations.Sketch.half_action
#check BGT.Gap.Power.Rotations.Sketch.half_joint
#print axioms BGT.Gap.Power.Rotations.Sketch.half_joint
#check BGT.Gap.Power.Rotations.Sketch.half_joint_close
#print axioms BGT.Gap.Power.Rotations.Sketch.half_joint_close
#check BGT.Gap.Power.Rotations.Sketch.half_shadow
#print axioms BGT.Gap.Power.Rotations.Sketch.half_shadow
#check BGT.Gap.Power.Rotations.Sketch.lift_half
#print axioms BGT.Gap.Power.Rotations.Sketch.lift_half
#check BGT.Gap.Power.Rotations.Sketch.terminal_correct
#print axioms BGT.Gap.Power.Rotations.Sketch.terminal_correct
#check BGT.Gap.Power.Rotations.Sketch.terminal_orbit_count
#print axioms BGT.Gap.Power.Rotations.Sketch.terminal_orbit_count
#check BGT.Gap.Power.Rotations.Sketch.terminal_cross
#print axioms BGT.Gap.Power.Rotations.Sketch.terminal_cross
#check BGT.Gap.Power.Rotations.Sketch.terminal_end
#print axioms BGT.Gap.Power.Rotations.Sketch.terminal_end
#check BGT.Gap.Power.Rotations.Sketch.fast_fee
#print axioms BGT.Gap.Power.Rotations.Sketch.fast_fee
#check BGT.Gap.Power.Rotations.Sketch.first_fee
#print axioms BGT.Gap.Power.Rotations.Sketch.first_fee
#check BGT.Gap.Power.Rotations.Sketch.second_fee
#print axioms BGT.Gap.Power.Rotations.Sketch.second_fee
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.Scattered.fill
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.Scattered.fill
#check BGT.Gap.Power.Rotations.Sketch.terminal_finish
#print axioms BGT.Gap.Power.Rotations.Sketch.terminal_finish
#check BGT.Gap.Power.Rotations.Sketch.terminal_front
#print axioms BGT.Gap.Power.Rotations.Sketch.terminal_front
#check BGT.Gap.Power.Rotations.Sketch.TerminalScalar.labels
#print axioms BGT.Gap.Power.Rotations.Sketch.TerminalScalar.labels
#check BGT.Gap.Power.Rotations.Sketch.shadow_columns
#print axioms BGT.Gap.Power.Rotations.Sketch.shadow_columns
#check BGT.Gap.Power.Rotations.Sketch.both_alphabet
#print axioms BGT.Gap.Power.Rotations.Sketch.both_alphabet
#check BGT.Gap.Power.Rotations.Sketch.both_inverses
#print axioms BGT.Gap.Power.Rotations.Sketch.both_inverses
#check BGT.Gap.Power.Rotations.Sketch.both_words
#print axioms BGT.Gap.Power.Rotations.Sketch.both_words
#check BGT.Gap.Power.Rotations.Sketch.terminal_endpoint
#print axioms BGT.Gap.Power.Rotations.Sketch.terminal_endpoint
#check BGT.Gap.Power.Rotations.Sketch.terminal_inputs
#print axioms BGT.Gap.Power.Rotations.Sketch.terminal_inputs
#check BGT.Gap.Power.Rotations.Sketch.chunk_loop_actual
#print axioms BGT.Gap.Power.Rotations.Sketch.chunk_loop_actual
#check BGT.Gap.Power.Rotations.Sketch.terminal_adjust_room
#print axioms BGT.Gap.Power.Rotations.Sketch.terminal_adjust_room
#check BGT.Gap.Power.Rotations.Sketch.terminal_conjugates
#print axioms BGT.Gap.Power.Rotations.Sketch.terminal_conjugates
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.shadows_thin
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.shadows_thin
#check BGT.Gap.Power.Rotations.Sketch.MatchWord.mul
#print axioms BGT.Gap.Power.Rotations.Sketch.MatchWord.mul
#check BGT.Gap.Power.Rotations.Sketch.ud_pair_bound
#print axioms BGT.Gap.Power.Rotations.Sketch.ud_pair_bound
#check BGT.Gap.Power.Rotations.Sketch.Design.boundary_plane
#print axioms BGT.Gap.Power.Rotations.Sketch.Design.boundary_plane
#check BGT.Gap.Power.Rotations.Sketch.Design.terminal_orbit
#print axioms BGT.Gap.Power.Rotations.Sketch.Design.terminal_orbit
#check BGT.Gap.Power.Rotations.Sketch.MatchWord.gap
#print axioms BGT.Gap.Power.Rotations.Sketch.MatchWord.gap
#check BGT.Gap.Power.Rotations.Sketch.ce_near_unit
#print axioms BGT.Gap.Power.Rotations.Sketch.ce_near_unit
#check BGT.Gap.Power.Rotations.Sketch.outer_gap
#print axioms BGT.Gap.Power.Rotations.Sketch.outer_gap
#check BGT.Gap.Power.Rotations.Sketch.terminal_pass
#print axioms BGT.Gap.Power.Rotations.Sketch.terminal_pass
#check BGT.Gap.Power.Rotations.Sketch.TermPayment.mono
#print axioms BGT.Gap.Power.Rotations.Sketch.TermPayment.mono
#check BGT.Gap.Power.Rotations.Sketch.TermPayment.transfer
#print axioms BGT.Gap.Power.Rotations.Sketch.TermPayment.transfer
#check BGT.Gap.Power.Rotations.Sketch.TerminalScalar.keep
#print axioms BGT.Gap.Power.Rotations.Sketch.TerminalScalar.keep
#check BGT.Gap.Power.Rotations.Sketch.ScalarPlane.terminal
#print axioms BGT.Gap.Power.Rotations.Sketch.ScalarPlane.terminal
#check BGT.Gap.Power.Rotations.Sketch.termSmall_fit
#print axioms BGT.Gap.Power.Rotations.Sketch.termSmall_fit
#check BGT.Gap.Power.Rotations.Sketch.terminal_price
#print axioms BGT.Gap.Power.Rotations.Sketch.terminal_price
#check BGT.Gap.Power.Rotations.Sketch.front_le
#print axioms BGT.Gap.Power.Rotations.Sketch.front_le
#check BGT.Gap.Power.Rotations.Sketch.terminal_cost
#print axioms BGT.Gap.Power.Rotations.Sketch.terminal_cost
#check BGT.Gap.Power.Rotations.Sketch.terminal_radius
#print axioms BGT.Gap.Power.Rotations.Sketch.terminal_radius
#check BGT.Gap.Power.Rotations.Sketch.terminal_lengths
#print axioms BGT.Gap.Power.Rotations.Sketch.terminal_lengths
#check BGT.Gap.Power.Rotations.Sketch.terminal_pair
#print axioms BGT.Gap.Power.Rotations.Sketch.terminal_pair
#check BGT.Gap.Power.Rotations.Sketch.terminal_range
#print axioms BGT.Gap.Power.Rotations.Sketch.terminal_range
#check BGT.Gap.Power.Rotations.Sketch.terminal_reject
#print axioms BGT.Gap.Power.Rotations.Sketch.terminal_reject
#check BGT.Gap.Power.Rotations.Sketch.allAxes_correction
#print axioms BGT.Gap.Power.Rotations.Sketch.allAxes_correction
#check BGT.Gap.Power.Rotations.Sketch.tailAxes_gap
#print axioms BGT.Gap.Power.Rotations.Sketch.tailAxes_gap
#check BGT.Gap.Power.Rotations.Sketch.tailAxes_rank
#print axioms BGT.Gap.Power.Rotations.Sketch.tailAxes_rank
#check BGT.Gap.Power.Rotations.Sketch.TerminalScalar.restricted_fine
#print axioms BGT.Gap.Power.Rotations.Sketch.TerminalScalar.restricted_fine
#check BGT.Gap.Power.Rotations.Sketch.TerminalScalar.restricted_gap
#print axioms BGT.Gap.Power.Rotations.Sketch.TerminalScalar.restricted_gap
#check BGT.Gap.Power.Rotations.Sketch.TerminalScalar.column
#print axioms BGT.Gap.Power.Rotations.Sketch.TerminalScalar.column
#check BGT.Gap.Power.Rotations.Sketch.slice_on_one
#print axioms BGT.Gap.Power.Rotations.Sketch.slice_on_one
#check BGT.Gap.Power.Rotations.Sketch.TerminalSize.choose
#print axioms BGT.Gap.Power.Rotations.Sketch.TerminalSize.choose
#check BGT.Gap.Power.Rotations.Sketch.terminal_shift
#print axioms BGT.Gap.Power.Rotations.Sketch.terminal_shift
#check BGT.Gap.Power.Rotations.Sketch.TerminalScalar.shrink
#print axioms BGT.Gap.Power.Rotations.Sketch.TerminalScalar.shrink
#check BGT.Gap.Power.Rotations.Sketch.shrink_label
#print axioms BGT.Gap.Power.Rotations.Sketch.shrink_label
#check BGT.Gap.Power.Rotations.Sketch.tail_shrink
#print axioms BGT.Gap.Power.Rotations.Sketch.tail_shrink
#check BGT.Gap.Power.Rotations.Sketch.TerminalSize.prices
#print axioms BGT.Gap.Power.Rotations.Sketch.TerminalSize.prices
#check BGT.Gap.Power.Rotations.Sketch.terminal_log
#print axioms BGT.Gap.Power.Rotations.Sketch.terminal_log
#check BGT.Gap.Power.Rotations.Sketch.terminal_log_bound
#print axioms BGT.Gap.Power.Rotations.Sketch.terminal_log_bound
#check BGT.Gap.Power.Rotations.Sketch.terminal_long
#print axioms BGT.Gap.Power.Rotations.Sketch.terminal_long
#check BGT.Gap.Power.Rotations.Sketch.terminal_slope
#print axioms BGT.Gap.Power.Rotations.Sketch.terminal_slope
#check BGT.Gap.Power.Rotations.Sketch.term_sublength
#print axioms BGT.Gap.Power.Rotations.Sketch.term_sublength
#check BGT.Gap.Power.Rotations.Sketch.terminal_cell
#print axioms BGT.Gap.Power.Rotations.Sketch.terminal_cell
#check BGT.Gap.Power.Rotations.Sketch.end_tolls
#print axioms BGT.Gap.Power.Rotations.Sketch.end_tolls
#check BGT.Gap.Power.Rotations.Sketch.termE_small
#print axioms BGT.Gap.Power.Rotations.Sketch.termE_small
#check BGT.Gap.Power.Rotations.Sketch.terminal_transfer
#print axioms BGT.Gap.Power.Rotations.Sketch.terminal_transfer
#check BGT.Gap.Power.Rotations.Sketch.TerminalScalar.turns
#print axioms BGT.Gap.Power.Rotations.Sketch.TerminalScalar.turns
#check BGT.Gap.Power.Rotations.Sketch.terminal_turn
#print axioms BGT.Gap.Power.Rotations.Sketch.terminal_turn
#check BGT.Gap.Power.Rotations.Sketch.local_window_cap
#print axioms BGT.Gap.Power.Rotations.Sketch.local_window_cap
#check BGT.Gap.Power.Rotations.Sketch.window_volume
#print axioms BGT.Gap.Power.Rotations.Sketch.window_volume
#check BGT.Gap.Power.Rotations.blockRank_agrees
#print axioms BGT.Gap.Power.Rotations.blockRank_agrees
#check BGT.Gap.Power.Rotations.Sketch.medium_scale
#print axioms BGT.Gap.Power.Rotations.Sketch.medium_scale
#check BGT.Gap.Power.Rotations.Medium.Sketch.projected_packing
#print axioms BGT.Gap.Power.Rotations.Medium.Sketch.projected_packing
#check BGT.Gap.Power.Rotations.Sketch.TerminalSize.room
#print axioms BGT.Gap.Power.Rotations.Sketch.TerminalSize.room
#check BGT.Gap.Power.Rotations.Sketch.Design.preliminary_advance
#print axioms BGT.Gap.Power.Rotations.Sketch.Design.preliminary_advance
#check BGT.Gap.Power.Rotations.Sketch.bridge_charge
#print axioms BGT.Gap.Power.Rotations.Sketch.bridge_charge
#check BGT.Gap.Power.Rotations.Sketch.bridge_size
#print axioms BGT.Gap.Power.Rotations.Sketch.bridge_size
#check BGT.Gap.Power.Rotations.Sketch.ramsey_cost
#print axioms BGT.Gap.Power.Rotations.Sketch.ramsey_cost
#check BGT.Gap.Power.Rotations.Sketch.first_short
#print axioms BGT.Gap.Power.Rotations.Sketch.first_short
#check BGT.Gap.Power.Rotations.Sketch.middle_room
#print axioms BGT.Gap.Power.Rotations.Sketch.middle_room
#check BGT.Gap.Power.Rotations.Sketch.projection_limit
#print axioms BGT.Gap.Power.Rotations.Sketch.projection_limit
#check BGT.Gap.Power.Rotations.Sketch.rich_clique
#print axioms BGT.Gap.Power.Rotations.Sketch.rich_clique
#check BGT.Gap.Power.Rotations.Sketch.Design.preliminary
#print axioms BGT.Gap.Power.Rotations.Sketch.Design.preliminary
#check BGT.Gap.Power.Rotations.Sketch.bridge_pair
#print axioms BGT.Gap.Power.Rotations.Sketch.bridge_pair
#check BGT.Gap.Power.Rotations.Sketch.find_neighbors
#print axioms BGT.Gap.Power.Rotations.Sketch.find_neighbors
#check BGT.Gap.Power.Rotations.Sketch.ramsey_small
#print axioms BGT.Gap.Power.Rotations.Sketch.ramsey_small
#check BGT.Gap.Power.Rotations.Sketch.resonant_limit
#print axioms BGT.Gap.Power.Rotations.Sketch.resonant_limit
#check BGT.Gap.Power.Rotations.Sketch.Design.least_opening
#print axioms BGT.Gap.Power.Rotations.Sketch.Design.least_opening
#check BGT.Gap.Power.Rotations.Sketch.Design.second_advance
#print axioms BGT.Gap.Power.Rotations.Sketch.Design.second_advance
#check BGT.Gap.Power.Rotations.Sketch.first_fits
#print axioms BGT.Gap.Power.Rotations.Sketch.first_fits
#check BGT.Gap.Power.Rotations.Sketch.next_fits
#print axioms BGT.Gap.Power.Rotations.Sketch.next_fits
#check BGT.Gap.Power.Rotations.Sketch.bridge_start
#print axioms BGT.Gap.Power.Rotations.Sketch.bridge_start
#check BGT.Gap.Power.Rotations.Sketch.Bulk.arc_budget
#print axioms BGT.Gap.Power.Rotations.Sketch.Bulk.arc_budget
#check BGT.Gap.Power.Rotations.Sketch.Disc.Quiet.charge
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.Quiet.charge
#check BGT.Gap.Power.Rotations.Sketch.Disc.Quiet.total
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.Quiet.total
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.dimensions
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.dimensions
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.trace_moment
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.trace_moment
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.trace_pair
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.trace_pair
#check BGT.Gap.Power.Rotations.Sketch.Bulk.many_large
#print axioms BGT.Gap.Power.Rotations.Sketch.Bulk.many_large
#check BGT.Gap.Power.Rotations.Sketch.Bulk.square_charge
#print axioms BGT.Gap.Power.Rotations.Sketch.Bulk.square_charge
#check BGT.Gap.Power.Rotations.Sketch.Bulk.cycle_grid
#print axioms BGT.Gap.Power.Rotations.Sketch.Bulk.cycle_grid
#check BGT.Gap.Power.Rotations.Sketch.Bulk.Grid.energy
#print axioms BGT.Gap.Power.Rotations.Sketch.Bulk.Grid.energy
#check BGT.Gap.Power.Rotations.Sketch.Bulk.Grid.inner_energy
#print axioms BGT.Gap.Power.Rotations.Sketch.Bulk.Grid.inner_energy
#check BGT.Gap.Power.Rotations.Sketch.Bulk.Grid.inner_sum
#print axioms BGT.Gap.Power.Rotations.Sketch.Bulk.Grid.inner_sum
#check BGT.Gap.Power.Rotations.Sketch.Bulk.Grid.lower
#print axioms BGT.Gap.Power.Rotations.Sketch.Bulk.Grid.lower
#check BGT.Gap.Power.Rotations.Sketch.Bulk.Grid.mass
#print axioms BGT.Gap.Power.Rotations.Sketch.Bulk.Grid.mass
#check BGT.Gap.Power.Rotations.Sketch.Bulk.lens_upper
#print axioms BGT.Gap.Power.Rotations.Sketch.Bulk.lens_upper
#check BGT.Gap.Power.Rotations.Sketch.Bulk.excess_nonneg
#print axioms BGT.Gap.Power.Rotations.Sketch.Bulk.excess_nonneg
#check BGT.Gap.Power.Rotations.Sketch.Bulk.point_charge
#print axioms BGT.Gap.Power.Rotations.Sketch.Bulk.point_charge
#check BGT.Gap.Power.Rotations.Sketch.Bulk.sum_charge
#print axioms BGT.Gap.Power.Rotations.Sketch.Bulk.sum_charge
#check BGT.Gap.Power.Rotations.Sketch.Bulk.Grid.cross
#print axioms BGT.Gap.Power.Rotations.Sketch.Bulk.Grid.cross
#check BGT.Gap.Power.Rotations.Sketch.Bulk.Grid.mono_zero
#print axioms BGT.Gap.Power.Rotations.Sketch.Bulk.Grid.mono_zero
#check BGT.Gap.Power.Rotations.Sketch.Bulk.twice_re
#print axioms BGT.Gap.Power.Rotations.Sketch.Bulk.twice_re
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.independent_scattering
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.independent_scattering
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.lens_total
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.lens_total
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.tracePart_real
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.tracePart_real
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.paired_mass
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.paired_mass
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.trace_sum
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.trace_sum
#check BGT.Gap.Power.Rotations.Sketch.Bulk.compare_lens
#print axioms BGT.Gap.Power.Rotations.Sketch.Bulk.compare_lens
#check BGT.Gap.Power.Rotations.Sketch.Bulk.compare_power
#print axioms BGT.Gap.Power.Rotations.Sketch.Bulk.compare_power
#check BGT.Gap.Power.Rotations.Sketch.Bulk.lens_close
#print axioms BGT.Gap.Power.Rotations.Sketch.Bulk.lens_close
#check BGT.Gap.Power.Rotations.Sketch.Bulk.Grid.density
#print axioms BGT.Gap.Power.Rotations.Sketch.Bulk.Grid.density
#check BGT.Gap.Power.Rotations.Sketch.Bulk.near_weight
#print axioms BGT.Gap.Power.Rotations.Sketch.Bulk.near_weight
#check BGT.Gap.Power.Rotations.Sketch.Bulk.piece_small
#print axioms BGT.Gap.Power.Rotations.Sketch.Bulk.piece_small
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.other_polar
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.other_polar
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.scales
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.scales
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.sizes
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.sizes
#check BGT.Gap.Power.Rotations.Sketch.Bulk.sum_positive
#print axioms BGT.Gap.Power.Rotations.Sketch.Bulk.sum_positive
#check BGT.Gap.Power.Rotations.Sketch.Bulk.scatter
#print axioms BGT.Gap.Power.Rotations.Sketch.Bulk.scatter
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.strong_scattered
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.strong_scattered
#check BGT.Gap.Power.Rotations.Sketch.Disc.real_signal
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.real_signal
#check BGT.Gap.Power.Rotations.Sketch.Disc.Window.strong
#print axioms BGT.Gap.Power.Rotations.Sketch.Disc.Window.strong
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.upper_mass
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.upper_mass
#check BGT.Gap.Power.Rotations.Sketch.Spectrum.width_fit
#print axioms BGT.Gap.Power.Rotations.Sketch.Spectrum.width_fit
#check BGT.Gap.Power.Rotations.Sketch.longer_eliminate
#print axioms BGT.Gap.Power.Rotations.Sketch.longer_eliminate
#check BGT.Gap.Power.Rotations.Sketch.longer_seed
#print axioms BGT.Gap.Power.Rotations.Sketch.longer_seed
#check BGT.Gap.Power.Rotations.Sketch.longer_select
#print axioms BGT.Gap.Power.Rotations.Sketch.longer_select
#check BGT.Gap.Power.Rotations.Sketch.longer_delta
#print axioms BGT.Gap.Power.Rotations.Sketch.longer_delta
#check BGT.Gap.Power.Rotations.Sketch.longer_dense
#print axioms BGT.Gap.Power.Rotations.Sketch.longer_dense
#check BGT.Gap.Power.Rotations.Sketch.longer_slots
#print axioms BGT.Gap.Power.Rotations.Sketch.longer_slots
#check BGT.Gap.Power.Rotations.Sketch.pressure_saved
#print axioms BGT.Gap.Power.Rotations.Sketch.pressure_saved
#check BGT.Gap.Power.Rotations.Sketch.reserved_precision
#print axioms BGT.Gap.Power.Rotations.Sketch.reserved_precision
#check BGT.Gap.Power.Rotations.Sketch.reserved_width
#print axioms BGT.Gap.Power.Rotations.Sketch.reserved_width
#check BGT.Gap.Power.Rotations.ConvexDense.dense
#print axioms BGT.Gap.Power.Rotations.ConvexDense.dense
#check BGT.Gap.Power.Rotations.ConvexDense.descend
#print axioms BGT.Gap.Power.Rotations.ConvexDense.descend
#check BGT.Gap.Power.Rotations.convex_add
#print axioms BGT.Gap.Power.Rotations.convex_add
#check BGT.Gap.Power.Rotations.convex_seed
#print axioms BGT.Gap.Power.Rotations.convex_seed
#check BGT.Gap.Power.Rotations.variable_saving
#print axioms BGT.Gap.Power.Rotations.variable_saving
#check BGT.Gap.Power.Rotations.convex_next
#print axioms BGT.Gap.Power.Rotations.convex_next
#check BGT.Gap.Power.Rotations.Sketch.convex_packing
#print axioms BGT.Gap.Power.Rotations.Sketch.convex_packing
#check BGT.Gap.Power.Rotations.convex_selection
#print axioms BGT.Gap.Power.Rotations.convex_selection
#check BGT.Gap.Power.Rotations.Sketch.product_limit
#print axioms BGT.Gap.Power.Rotations.Sketch.product_limit
#check BGT.Gap.Power.Rotations.Sketch.product_slack
#print axioms BGT.Gap.Power.Rotations.Sketch.product_slack
#check BGT.Gap.Power.Rotations.Sketch.product_width
#print axioms BGT.Gap.Power.Rotations.Sketch.product_width
#check BGT.Gap.Power.Rotations.Sketch.Mesh.pack
#print axioms BGT.Gap.Power.Rotations.Sketch.Mesh.pack
#check BGT.Gap.Power.Rotations.cell_base
#print axioms BGT.Gap.Power.Rotations.cell_base
#check BGT.Gap.Power.Rotations.cell_mono
#print axioms BGT.Gap.Power.Rotations.cell_mono
#check BGT.Gap.Power.Rotations.cell_payment
#print axioms BGT.Gap.Power.Rotations.cell_payment
#check BGT.Gap.Power.Rotations.cell_price
#print axioms BGT.Gap.Power.Rotations.cell_price
#check BGT.Gap.Power.Rotations.main_rank_price
#print axioms BGT.Gap.Power.Rotations.main_rank_price
#check BGT.Gap.Power.Rotations.pair_limit
#print axioms BGT.Gap.Power.Rotations.pair_limit
#check BGT.Gap.Power.Rotations.pair_room
#print axioms BGT.Gap.Power.Rotations.pair_room
#check BGT.Gap.Power.Rotations.record_index
#print axioms BGT.Gap.Power.Rotations.record_index
#check BGT.Gap.Power.Rotations.column_allowance
#print axioms BGT.Gap.Power.Rotations.column_allowance
#check BGT.Gap.Power.Rotations.Sketch.ReserveExpansion.early
#print axioms BGT.Gap.Power.Rotations.Sketch.ReserveExpansion.early
#check BGT.Gap.Power.Rotations.Sketch.ReserveExpansion.small
#print axioms BGT.Gap.Power.Rotations.Sketch.ReserveExpansion.small
#check BGT.Gap.Power.Rotations.dense_entry
#print axioms BGT.Gap.Power.Rotations.dense_entry
#check BGT.Gap.Power.Rotations.Sketch.longer_case
#print axioms BGT.Gap.Power.Rotations.Sketch.longer_case
#check BGT.Gap.Power.Rotations.cap_length
#print axioms BGT.Gap.Power.Rotations.cap_length
#check BGT.Gap.Power.Rotations.cap_span
#print axioms BGT.Gap.Power.Rotations.cap_span
#check BGT.Gap.Power.Rotations.Sketch.cover_compare
#print axioms BGT.Gap.Power.Rotations.Sketch.cover_compare
#check BGT.Gap.Power.Rotations.Sketch.cover_fine
#print axioms BGT.Gap.Power.Rotations.Sketch.cover_fine
#check BGT.Gap.Power.Rotations.Sketch.cutoff_power
#print axioms BGT.Gap.Power.Rotations.Sketch.cutoff_power
#check BGT.Gap.Power.Rotations.Sketch.nested_compare
#print axioms BGT.Gap.Power.Rotations.Sketch.nested_compare
#check BGT.Gap.Power.Rotations.Sketch.nested_dim
#print axioms BGT.Gap.Power.Rotations.Sketch.nested_dim
#check BGT.Gap.Power.Rotations.Sketch.nested_round
#print axioms BGT.Gap.Power.Rotations.Sketch.nested_round
#check BGT.Gap.Power.Rotations.Sketch.nested_scale
#print axioms BGT.Gap.Power.Rotations.Sketch.nested_scale
#check BGT.Gap.Power.Rotations.Shorter.Pilot.Sketch.projected_packing
#print axioms BGT.Gap.Power.Rotations.Shorter.Pilot.Sketch.projected_packing
#check BGT.Gap.Power.Rotations.Shorter.Sketch.pilot_scale
#print axioms BGT.Gap.Power.Rotations.Shorter.Sketch.pilot_scale
#check BGT.Gap.Power.Rotations.Shorter.Sketch.uniform_packing
#print axioms BGT.Gap.Power.Rotations.Shorter.Sketch.uniform_packing
#check BGT.Gap.Power.Rotations.Sketch.fineBits_cover
#print axioms BGT.Gap.Power.Rotations.Sketch.fineBits_cover
#check BGT.Gap.Power.Rotations.Sketch.fineBits_old
#print axioms BGT.Gap.Power.Rotations.Sketch.fineBits_old
#check BGT.Gap.Power.Rotations.Sketch.fineBits_round
#print axioms BGT.Gap.Power.Rotations.Sketch.fineBits_round
#check BGT.Gap.Power.Rotations.Sketch.shadow_fine
#print axioms BGT.Gap.Power.Rotations.Sketch.shadow_fine
#check BGT.Gap.Power.Rotations.Sketch.Design.telescope_mesh
#print axioms BGT.Gap.Power.Rotations.Sketch.Design.telescope_mesh
#check BGT.Gap.Power.Rotations.Sketch.Design.terminal_crude
#print axioms BGT.Gap.Power.Rotations.Sketch.Design.terminal_crude
#check BGT.Gap.Power.Rotations.Sketch.bridge_last
#print axioms BGT.Gap.Power.Rotations.Sketch.bridge_last
#check BGT.Gap.Power.Rotations.Sketch.bridge_screen_fee
#print axioms BGT.Gap.Power.Rotations.Sketch.bridge_screen_fee
#check BGT.Gap.Power.Rotations.Shorter.Rapid.Sketch.projected_packing
#print axioms BGT.Gap.Power.Rotations.Shorter.Rapid.Sketch.projected_packing
#check BGT.Gap.Power.Rotations.Sketch.Ready.retry
#print axioms BGT.Gap.Power.Rotations.Sketch.Ready.retry
#check BGT.Gap.Power.Rotations.Sketch.Ready.terminal_screen
#print axioms BGT.Gap.Power.Rotations.Sketch.Ready.terminal_screen
#check BGT.Gap.Power.Rotations.Sketch.terminal_room
#print axioms BGT.Gap.Power.Rotations.Sketch.terminal_room
#check BGT.Gap.Power.Rotations.Sketch.terminal_trace_parameters
#print axioms BGT.Gap.Power.Rotations.Sketch.terminal_trace_parameters
#check BGT.Gap.Power.Rotations.Sketch.terminal_trace_budget
#print axioms BGT.Gap.Power.Rotations.Sketch.terminal_trace_budget
#check BGT.Gap.Power.Rotations.Sketch.swift_fee
#print axioms BGT.Gap.Power.Rotations.Sketch.swift_fee
#check BGT.Gap.Power.Rotations.Faster.Sketch.uniform_packing
#print axioms BGT.Gap.Power.Rotations.Faster.Sketch.uniform_packing
#check BGT.Gap.Power.Rotations.Faster.Pilot.Sketch.projected_packing
#print axioms BGT.Gap.Power.Rotations.Faster.Pilot.Sketch.projected_packing
#check BGT.Gap.Power.Rotations.Faster.Rapid.Sketch.projected_packing
#print axioms BGT.Gap.Power.Rotations.Faster.Rapid.Sketch.projected_packing
#check BGT.Gap.Power.Rotations.Faster.Sketch.pilot_scale
#print axioms BGT.Gap.Power.Rotations.Faster.Sketch.pilot_scale
#check BGT.Gap.Power.Rotations.Sketch.swift_compare
#print axioms BGT.Gap.Power.Rotations.Sketch.swift_compare
#check BGT.Gap.Power.Rotations.Sketch.swift_cutoff_power
#print axioms BGT.Gap.Power.Rotations.Sketch.swift_cutoff_power
#check BGT.Gap.Power.Rotations.Sketch.swift_dim
#print axioms BGT.Gap.Power.Rotations.Sketch.swift_dim
#check BGT.Gap.Power.Rotations.Sketch.swift_round
#print axioms BGT.Gap.Power.Rotations.Sketch.swift_round
#check BGT.Gap.Power.Rotations.Sketch.swift_scale
#print axioms BGT.Gap.Power.Rotations.Sketch.swift_scale
#check BGT.Gap.Power.Rotations.last_entry
#print axioms BGT.Gap.Power.Rotations.last_entry
#check BGT.Gap.Power.Rotations.Sketch.range_three_payment
#print axioms BGT.Gap.Power.Rotations.Sketch.range_three_payment
#check BGT.Gap.Power.Rotations.Sketch.range_two_payment
#print axioms BGT.Gap.Power.Rotations.Sketch.range_two_payment
#check BGT.Gap.Power.Rotations.Sketch.ReserveExpansion.smallest
#print axioms BGT.Gap.Power.Rotations.Sketch.ReserveExpansion.smallest
#check BGT.Gap.Power.Rotations.Sketch.range_three_law
#print axioms BGT.Gap.Power.Rotations.Sketch.range_three_law
#check BGT.Gap.Power.Rotations.Sketch.range_two_law
#print axioms BGT.Gap.Power.Rotations.Sketch.range_two_law
#check BGT.Gap.Power.Rotations.Sketch.swift_law
#print axioms BGT.Gap.Power.Rotations.Sketch.swift_law
#check BGT.Gap.Power.Rotations.Closing.Sketch.uniform_packing
#print axioms BGT.Gap.Power.Rotations.Closing.Sketch.uniform_packing
#check BGT.Gap.Power.Rotations.Closing.Pilot.Sketch.projected_packing
#print axioms BGT.Gap.Power.Rotations.Closing.Pilot.Sketch.projected_packing
#check BGT.Gap.Power.Rotations.Closing.Rapid.Sketch.projected_packing
#print axioms BGT.Gap.Power.Rotations.Closing.Rapid.Sketch.projected_packing
#check BGT.Gap.Power.Rotations.Closing.Sketch.pilot_scale
#print axioms BGT.Gap.Power.Rotations.Closing.Sketch.pilot_scale
#check BGT.Gap.Power.Rotations.Pace.Sketch.uniform_packing
#print axioms BGT.Gap.Power.Rotations.Pace.Sketch.uniform_packing
#check BGT.Gap.Power.Rotations.Pace.Pilot.Sketch.projected_packing
#print axioms BGT.Gap.Power.Rotations.Pace.Pilot.Sketch.projected_packing
#check BGT.Gap.Power.Rotations.Pace.Rapid.Sketch.projected_packing
#print axioms BGT.Gap.Power.Rotations.Pace.Rapid.Sketch.projected_packing
#check BGT.Gap.Power.Rotations.Pace.Sketch.pilot_scale
#print axioms BGT.Gap.Power.Rotations.Pace.Sketch.pilot_scale

set_option maxHeartbeats 0 in
open Lean in
run_cmd do
  let env ← getEnv
  let files ← (System.FilePath.mk "PowerGap").readDir
  let modules := files.filterMap fun file =>
    match file.fileName.dropSuffix? ".lean" with
    | some stem => some (`PowerGap ++ .mkSimple stem.toString)
    | none => none
  for m in modules do
    unless env.header.moduleNames.contains m do
      throwError "Audit missing module {m}"
  let project := env.header.moduleNames.map fun m => modules.contains m
  let mut checked := 0
  for (n, ci) in env.constants do
    if let some idx := env.getModuleIdxFor? n then
      if project[idx.toNat]! then
        if ci.isAxiom then throwError "Project axiom {n}"
        if ci matches .thmInfo _ then
          checked := checked + 1
          for ax in ← collectAxioms n do
            unless [`propext, `Classical.choice, `Quot.sound].contains ax do
              throwError "{n} depends on {ax}"
  if checked < 4396 then throwError "Only {checked} theorems were audited"
  logInfo m!"Checked {checked} theorems in {modules.size} PowerGap modules."
